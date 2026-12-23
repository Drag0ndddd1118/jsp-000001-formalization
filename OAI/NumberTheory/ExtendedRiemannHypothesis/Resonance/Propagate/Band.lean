module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
public import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# The band of normalized horizontal momentum

In the propagation lemma (t:prop), an estimate is sought at each node
when the normalized horizontal momentum (horizontal momentum divided
by assigned degree) lies in the node's band. This is a fixed interval
(the window) progressively trimmed with node height.

This file controls errors when the estimate is propagated across

* a multiplication with pinning as in (t:pin);
* a permutation, using the large wall of the controller.

In each case we want to propagate through a product `x * y`. If output
momentum `P = Px + Py` is in band, the relevant operand momenta are
again in band: their normalized horizontals are sufficiently close to
the output's. Across other gates propagation costs no band loss.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

namespace Propagate

/-- A closed interval in [B⁻², q], used for normalized horizontal momentum. -/
structure Window (p : Params q) where
  left : ℝ
  right : ℝ
  left_bound : p.eta ≤ left
  right_bound : right ≤ q

namespace Window

variable {p : Params q}

def trims (w : Window p) (h : ℕ) : Set ℝ :=
  Set.Icc (w.left + h * (p.B ^ 8)⁻¹) (w.right - h * (p.B ^ 8)⁻¹)

/-- The band of a node of degree `i` and height `h`. -/
def band (w : Window p) (i h : ℕ) : Set Plane :=
  {P | P 0 / i ∈ w.trims h}

@[simp] lemma trims_zero (w : Window p) : w.trims 0 = Set.Icc w.left w.right := by
  simp [trims]

variable (w : Window p) {h h' i : ℕ} {P : Plane}

lemma trims_antitone : Antitone w.trims := by
  intro h h' hle
  have ht : (h : ℝ) * (p.B ^ 8)⁻¹ ≤ h' * (p.B ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by have := p.B_pos; positivity)
  exact Set.Icc_subset_Icc (add_le_add le_rfl ht) (sub_le_sub le_rfl ht)

lemma band_antitone : Antitone (w.band i) :=
  fun _ _ h _ hP => w.trims_antitone h hP

lemma band_bounds (hP : P ∈ w.band i h) :
    w.left ≤ P 0 / i ∧ P 0 / i ≤ w.right := by
  change P 0 / i ∈ Set.Icc _ _
  rw [← trims_zero]
  exact w.trims_antitone (Nat.zero_le h) hP

lemma div_le (hP : P ∈ w.band i h) : P 0 / i ≤ q :=
  (w.band_bounds hP).2.trans w.right_bound

lemma eta_le (hi : 0 < i) (hP : P ∈ w.band i h) : p.eta ≤ P 0 := by
  have a := w.left_bound.trans (w.band_bounds hP).1
  have b : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact le_trans (le_mul_of_one_le_right p.eta_pos.le b) ((le_div_iff₀ (by positivity)).mp a)

lemma backstep {s t : ℝ} (ht : t ∈ w.trims (h + 1))
    (hst : |s - t| ≤ (p.B ^ 8)⁻¹) : s ∈ w.trims h := by
  simp only [trims, Set.mem_Icc, Nat.cast_add, Nat.cast_one] at ht ⊢
  obtain ⟨l, u⟩ := abs_le.mp hst
  constructor <;> linarith

lemma step_controller (hi : 0 < i)
    {Px Py : Plane} (hP : Px + Py ∈ w.band i (h + 1))
    (hctrl : p.B ^ 6000 * |Px 0| ≤ p.B ^ 4) :
    Py ∈ w.band i h := by
  refine w.backstep hP ?_
  change |Py 0 / i - (Px 0 + Py 0) / i| ≤ (p.B ^ 8)⁻¹
  rw [← sub_div, show Py 0 - (Px 0 + Py 0) = -Px 0 by ring,
    abs_div, abs_neg, Nat.abs_cast]
  exact (
Classical.byContradiction fun (h : ¬|WithLp.ofLp Px (0 : Fin (2 : ℕ))| / (↑i : ℝ) ≤ (Params.B p ^ (8 : ℕ))⁻¹) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 14779792));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ) * |WithLp.ofLp Px (0 : Fin (2 : ℕ))|)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ))) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp Px (0 : Fin (2 : ℕ))|)
      _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))⁻¹) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)⁻¹) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.full _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.full _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.atomP _p24;
  let _p41 := Transcendence.Arith.Scl.Pack.atomM _p37;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ) * |WithLp.ofLp Px (0 : Fin (2 : ℕ))|))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p28)
                (Transcendence.Arith.Scl.Pack.atomP _p25)
                (Transcendence.Arith.Scl.liftLe true (Params.B p ^ (6000 : ℕ) * |WithLp.ofLp Px (0 : Fin (2 : ℕ))|)
                  (Params.B p ^ (4 : ℕ)) hctrl
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (6000 : ℕ))
                        |WithLp.ofLp Px (0 : Fin (2 : ℕ))|).1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (6000 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                        (Params.B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p30))
                          (Transcendence.Arith.Scl.Pack.atomM _p31) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p30))
                                (Transcendence.Arith.Scl.Pack.atomP _p32) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p32))
                              (Transcendence.Arith.Scl.Pack.atomP _p31)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Params.B_ge p)))
                    (Transcendence.Arith.Scl.RealTerm.notLe |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                      Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.revLe
                        (Transcendence.Arith.Scl.RealTerm.le |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                          Transcendence.Arith.Scl.RealTerm.zero)
                        (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹) Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.skipGuard
                          (Transcendence.Arith.Scl.RealTerm.le |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero (↑i : ℝ)⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.le (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹)
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.Rules.mul_rules true |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                                          (↑i : ℝ)⁻¹).2.2.2.2.2.2.1
                          ((Transcendence.Arith.Scl.Rules.inv_rules true (↑i : ℝ)).2.2.2.1
                            (Transcendence.Arith.Scl.Rules.nat_rules i).1))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (Params.B p ^ (8 : ℕ))⁻¹
                          (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹)
                          ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (8 : ℕ))).2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (8 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)
                          (Transcendence.Arith.Scl.Asym.realNLe (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| / (↑i : ℝ))
                            (Params.B p ^ (8 : ℕ))⁻¹ h))))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1272449)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p17))
                (Transcendence.Arith.Scl.Pack.atomP _p39) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev Transcendence.Arith.Scl.RealTerm.zero
                (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p17))
                (Transcendence.Arith.Scl.Pack.atomP _p38) (Transcendence.Arith.Scl.Rules.log_one_rule true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1272449)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p39) (Transcendence.Arith.Scl.Pack.atomP _p37)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p25) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p40)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p22))
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (8 : ℕ))).1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 6000)
                  (Transcendence.Arith.Scl.Pack.atomM _p24))
                (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (6000 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                  (Transcendence.Arith.Scl.Pack.atomM _p22) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8) _p40)
                  (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (8 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p20) (Transcendence.Arith.Scl.Pack.atomM _p19)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (↑i : ℝ)).1))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 95807)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p36)
                (Transcendence.Arith.Scl.Pack.atomP _p18)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 95807)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p35))
                  (Transcendence.Arith.Scl.Pack.atomM _p34))
                (Transcendence.Arith.Scl.Pack.atomP _p36)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 383231)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p41
                (Transcendence.Arith.Scl.Pack.atomP _p35) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 95807)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p33))
                  (Transcendence.Arith.Scl.Pack.atomP _p34)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1496)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p41)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p33))
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 95807)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p18) _p40
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p30))
                    (Transcendence.Arith.Scl.Pack.atomM _p31) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p30))
                          (Transcendence.Arith.Scl.Pack.atomP _p32) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p32))
                        (Transcendence.Arith.Scl.Pack.atomP _p31)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp Px (0 : Fin (2 : ℕ))|)
                  (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)⁻¹))
                (Transcendence.Arith.Scl.Pack.atomM _p21)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p26)
                  (Transcendence.Arith.Scl.Pack.atomP _p20))
                ((Transcendence.Arith.Scl.Rules.mul_rules true |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                                          (↑i : ℝ)⁻¹).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (Params.B p ^ (8 : ℕ))⁻¹
                    (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹)
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (8 : ℕ))).2.2.2.1
                      (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (8 : ℕ)
                          (Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)
                    (Transcendence.Arith.Scl.Asym.realNLe (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| / (↑i : ℝ))
                      (Params.B p ^ (8 : ℕ))⁻¹ h))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p38)
                (Transcendence.Arith.Scl.Pack.atomP _p19)
                (Transcendence.Arith.Scl.liftLe true (1 : ℝ) (↑i : ℝ)
                  ((Transcendence.Arith.Scl.Rules.nat_rules i).2
                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (↑(0 : ℕ) : ℝ) (↑i : ℝ)
                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(0 : ℕ) : ℝ) Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.Scale.zeroLinear (↑(0 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (0 : ℕ))))
                      (Transcendence.Arith.Scl.Asym.natLt (0 : ℕ) i hi).1))
                  Transcendence.Arith.Scl.Rules.one_rule)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomP _p21)
                  (Transcendence.Arith.Scl.liftLt true (Params.B p ^ (8 : ℕ))⁻¹
                    (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹)
                    (Transcendence.Arith.Scl.Asym.realNLe (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| / (↑i : ℝ))
                      (Params.B p ^ (8 : ℕ))⁻¹ h)
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (8 : ℕ))).2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (8 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (Params.B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p30))
                            (Transcendence.Arith.Scl.Pack.atomM _p31) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p30))
                                  (Transcendence.Arith.Scl.Pack.atomP _p32) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p32))
                                (Transcendence.Arith.Scl.Pack.atomP _p31)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Params.B_ge p)))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp Px (0 : Fin (2 : ℕ))|))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ) * |WithLp.ofLp Px (0 : Fin (2 : ℕ))|))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp Px (0 : Fin (2 : ℕ))|)
                    (Transcendence.Arith.Scl.Pack.atomM _p27) (Transcendence.Arith.Scl.Pack.atomM _p26))
                  (Transcendence.Arith.Scl.Pack.atomP _p28)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (6000 : ℕ))
                                            |WithLp.ofLp Px (0 : Fin (2 : ℕ))|).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (6000 : ℕ))
                          |WithLp.ofLp Px (0 : Fin (2 : ℕ))|).1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (6000 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (Params.B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p30))
                            (Transcendence.Arith.Scl.Pack.atomM _p31) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p30))
                                  (Transcendence.Arith.Scl.Pack.atomP _p32) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p32))
                                (Transcendence.Arith.Scl.Pack.atomP _p31)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Params.B_ge p)))
                      (Transcendence.Arith.Scl.RealTerm.notLe |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                        Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹) Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.skipGuard
                            (Transcendence.Arith.Scl.RealTerm.le |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                              Transcendence.Arith.Scl.RealTerm.zero)
                            (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero (↑i : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.le (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹)
                              Transcendence.Arith.Scl.RealTerm.zero)
                            (Transcendence.Arith.Scl.Rules.mul_rules true |WithLp.ofLp Px (0 : Fin (2 : ℕ))|
                                            (↑i : ℝ)⁻¹).2.2.2.2.2.2.1
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (↑i : ℝ)).2.2.2.1
                              (Transcendence.Arith.Scl.Rules.nat_rules i).1))
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                            (Params.B p ^ (8 : ℕ))⁻¹ (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| * (↑i : ℝ)⁻¹)
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (8 : ℕ))).2.2.2.1
                              (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (8 : ℕ)
                                  (Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)
                            (Transcendence.Arith.Scl.Asym.realNLe (|WithLp.ofLp Px (0 : Fin (2 : ℕ))| / (↑i : ℝ))
                              (Params.B p ^ (8 : ℕ))⁻¹ h)))))))))))))
    (Eq.refl true)
)

end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
