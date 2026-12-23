module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

/-- A little above the lowest time `L`. -/
def L' (p : Params) : ℝ := 1 - ρ p / 2

namespace Frame

variable (c : Frame p)

/-- Forward invariant at degree `n`. -/
def Forward (n : ℕ) (P : Plane) : Prop :=
  -(ρ p / 100) - n * δ p ≤ c.lag (L' p) P

/-- Backward invariant at degree `n`. -/
def Target (n : ℕ) (P : Plane) : Prop :=
  0.8 + n * δ p ≤ c.ell P ∧
  P 0 ≤ 1.2 - n * δ p ∧
  c.lag (H p) P ≤ -(n * δ p)

/-- The anchor's momentum is here (inside its sector or small). -/
def Anchor (P : Plane) : Prop :=
  c.Iy.interior P ∨ p.M ^ 10 * ‖P‖ ≤ 1

/-- Each letter's momentum is here (inside the bit sector or small). -/
def Letter (P : Plane) : Prop :=
  c.Ix.interior P ∨ p.Z * ‖P‖ ≤ 1

/-- Consequences of a bound outside a sector from a holding wall. -/
lemma tiny {P : Plane} {ε : ℝ} (h : p.M ^ 4 * ‖P‖ ≤ ε) :
    |P 0| ≤ ε ∧ |c.ell P| ≤ ε ∧ ∀ t : ℝ, |t| ≤ 2 → |c.lag t P| ≤ ε := by
  have hM : 1 ≤ p.M := by linarith only [M_large p]
  refine ⟨le_trans (PiLp.norm_apply_le P 0) (le_trans ?_ h),
    (c.abs_ell_le _).trans (le_trans ?_ h),
    fun t ht ↦ (c.abs_lag_le ht _).trans h⟩
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) (by positivity)

private lemma tiny_anchor {P : Plane} (h : p.M ^ 10 * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ ρ p / 100 := by
  exact (
Classical.byContradiction fun (h_1 : ¬Params.M p ^ (4 : ℕ) * ‖P‖ ≤ (1 : ℝ) / (↑(Params.q p) : ℝ) / (100 : ℝ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 236784));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (10 : ℕ) * ‖P‖)) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (10 : ℕ))) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖P‖) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ))) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)⁻¹) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
      _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹))
      _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p19;
  let _p21 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      _p20;
  let _p22 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100)) _p21;
  let _p23 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.full _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p38 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹) _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.full _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.atomM _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p42 := Transcendence.Arith.Scl.Pack.atomP _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p44 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.full _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p48 := Transcendence.Arith.Scl.Pack.tail _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.tail _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.tail _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.atomP _p34;
  let _p58 := Transcendence.Arith.Scl.Pack.atomP _p32;
  let _p59 := Transcendence.Arith.Scl.Pack.atomM _p24;
  let _p60 := Transcendence.Arith.Scl.Pack.tail _p56;
  let _p61 := Transcendence.Arith.Scl.Pack.atomM _p51;
  let _p62 := Transcendence.Arith.Scl.Pack.atomP _p24;
  let _p63 := Transcendence.Arith.Scl.Pack.atomM _p52;
  let _p64 := Transcendence.Arith.Scl.Pack.atomP _p52;
  let _p65 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.full _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofLT
                (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹))
                (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.atomP _p36)
                (Transcendence.Arith.Scl.liftLt true ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)
                  (Params.M p ^ (4 : ℕ) * ‖P‖)
                  (Transcendence.Arith.Scl.Asym.realNLe (Params.M p ^ (4 : ℕ) * ‖P‖)
                    ((1 : ℝ) / (↑(Params.q p) : ℝ) / (100 : ℝ)) h_1)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38)) _p40 (nat_lit 99)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38)) _p42
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)⁻¹
                          ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                          ((Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.q p) : ℝ)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p44))
                                (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p44))
                                      (Transcendence.Arith.Scl.Pack.atomP _p46) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p46))
                                    (Transcendence.Arith.Scl.Pack.atomP _p45)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p))))
                          (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹) (↑(Params.q p) : ℝ)⁻¹
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                              (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1)
                                (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                          ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹))
                        (Transcendence.Arith.Scl.Pack.atomM _p41)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) (Transcendence.Arith.Scl.Pack.atomP _p39))
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)
                          ((1 : ℝ) / (↑(Params.q p) : ℝ)) false (nat_lit 1) (nat_lit 99)
                          (Transcendence.Arith.Scl.Rules.Scale.right ((1 : ℝ) / (↑(Params.q p) : ℝ)) (100 : ℝ)⁻¹ false
                            (nat_lit 1) (nat_lit 100)
                            (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 19549)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p23))
                  (Transcendence.Arith.Scl.Pack.atomP _p56) Transcendence.Arith.Scl.Rules.one_rule))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                  Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p54)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p23))
                  (Transcendence.Arith.Scl.Rules.log_one_rule true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 19549)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p56) (Transcendence.Arith.Scl.Pack.atomP _p51)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (10 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (nat_lit 10)
                    (Transcendence.Arith.Scl.Pack.atomM _p34))
                  (Transcendence.Arith.Scl.Pack.atomP _p48)
                  (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (10 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.atomP _p28)
                  (Transcendence.Arith.Scl.Rules.compareEq true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹) (↑(Params.q p) : ℝ)⁻¹
                    (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹) (↑(Params.q p) : ℝ)⁻¹
                      false (nat_lit 1) (nat_lit 0)
                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1)
                        (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                (Transcendence.Arith.Scl.Pack.atomM _p35) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p57)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p58)
                  (Transcendence.Arith.Scl.Pack.atomP _p33)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.q p) : ℝ)).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 639)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p27)
                  (Transcendence.Arith.Scl.Pack.atomP _p31)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 639)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6) _p59)
                  (Transcendence.Arith.Scl.Pack.atomM _p60))
                (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                  (nat_lit 15625) (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3) _p59)
                    (Transcendence.Arith.Scl.Pack.atomM _p55))
                  (Transcendence.Arith.Scl.Pack.atomP _p26)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                    (nat_lit 125) (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100))
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomP _p53))
                  (Transcendence.Arith.Scl.Pack.atomP _p25)
                  (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 100))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 5887)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p61 _p62
                (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 639)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6) _p63)
                  (Transcendence.Arith.Scl.Pack.atomP _p60)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3) _p63)
                  (Transcendence.Arith.Scl.Pack.atomP _p55)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p53)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p62)
                  (Transcendence.Arith.Scl.Pack.atomP _p50))
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 22)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p61)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p64)
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p50) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p64)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true)))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 639)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p31)
                _p58
                (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p))
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p44))
                    (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p44))
                          (Transcendence.Arith.Scl.Pack.atomP _p46) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                          (Transcendence.Arith.Scl.Pack.atomM _p46))
                        (Transcendence.Arith.Scl.Pack.atomP _p45)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                          (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p30) _p57
                  (Transcendence.Arith.Scl.liftLe true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                    (Params.M_lower p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66))
                      (Transcendence.Arith.Scl.Pack.atomM _p67) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66))
                            (Transcendence.Arith.Scl.Pack.atomP _p68)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p44))
                                (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p44))
                                      (Transcendence.Arith.Scl.Pack.atomP _p46) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p46))
                                    (Transcendence.Arith.Scl.Pack.atomP _p45)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p)))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                            (Transcendence.Arith.Scl.Pack.atomM _p68))
                          (Transcendence.Arith.Scl.Pack.atomP _p67)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                              (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.atomM _p26))
                  (Transcendence.Arith.Scl.Pack.atomP _p30)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                        false (nat_lit 1000) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 1000)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p44))
                        (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p44))
                              (Transcendence.Arith.Scl.Pack.atomP _p46) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p46))
                            (Transcendence.Arith.Scl.Pack.atomP _p45)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100)))
                  (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100))
                    (Transcendence.Arith.Scl.Pack.atomM _p28) (Transcendence.Arith.Scl.Pack.atomM _p25))
                  (Transcendence.Arith.Scl.Pack.atomP _p29)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)
                        ((1 : ℝ) / (↑(Params.q p) : ℝ)) false (nat_lit 1) (nat_lit 100)
                        (Transcendence.Arith.Scl.Rules.Scale.right ((1 : ℝ) / (↑(Params.q p) : ℝ)) (100 : ℝ)⁻¹ false
                          (nat_lit 1) (nat_lit 100)
                          (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)⁻¹
                      ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.q p) : ℝ)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                          (↑(Params.q p) : ℝ)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p44))
                            (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p44))
                                  (Transcendence.Arith.Scl.Pack.atomP _p46) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p46))
                                (Transcendence.Arith.Scl.Pack.atomP _p45)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p))))
                      (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹) (↑(Params.q p) : ℝ)⁻¹
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                          (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1)
                            (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                  (Transcendence.Arith.Scl.Pack.atomM _p36)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p35)
                    (Transcendence.Arith.Scl.Pack.atomP _p47))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                      ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹) (Params.M p ^ (4 : ℕ) * ‖P‖)
                      (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38)) _p40 (nat_lit 99)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38)) _p42
                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)⁻¹
                              ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                              ((Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.q p) : ℝ)).2.2.2.1
                                (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1)
                              (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                (↑(Params.q p) : ℝ)⁻¹
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                  (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.q p) : ℝ)⁻¹ false
                                    (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                              ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p41)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                              (Transcendence.Arith.Scl.Pack.atomP _p39))
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)
                              ((1 : ℝ) / (↑(Params.q p) : ℝ)) false (nat_lit 1) (nat_lit 99)
                              (Transcendence.Arith.Scl.Rules.Scale.right ((1 : ℝ) / (↑(Params.q p) : ℝ)) (100 : ℝ)⁻¹
                                false (nat_lit 1) (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.realNLe (Params.M p ^ (4 : ℕ) * ‖P‖)
                        ((1 : ℝ) / (↑(Params.q p) : ℝ) / (100 : ℝ)) h_1))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (10 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p49)
                  (Transcendence.Arith.Scl.Pack.atomP _p54)
                  (Transcendence.Arith.Scl.liftLe true (Params.M p ^ (10 : ℕ) * ‖P‖) (1 : ℝ) h
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (10 : ℕ)) ‖P‖).1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (10 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66))
                            (Transcendence.Arith.Scl.Pack.atomM _p67) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66))
                                  (Transcendence.Arith.Scl.Pack.atomP _p68)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p44))
                                      (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p44))
                                            (Transcendence.Arith.Scl.Pack.atomP _p46)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p46))
                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.q_lower p)))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p68))
                                (Transcendence.Arith.Scl.Pack.atomP _p67)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 1000) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                            (Eq.refl true))
                          (Params.M_lower p)))
                      (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                          (Params.M p ^ (4 : ℕ) * ‖P‖) Transcendence.Arith.Scl.RealTerm.zero
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹) (Params.M p ^ (4 : ℕ) * ‖P‖)
                            (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                              ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38)) _p40
                              (nat_lit 99)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                  ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38)) _p42
                                  (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)⁻¹ ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                    ((Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.q p) : ℝ)).2.2.2.1
                                      (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1)
                                    (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                      (↑(Params.q p) : ℝ)⁻¹
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                        (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.q p) : ℝ)⁻¹ false
                                          (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                    ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Pack.atomM _p41)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                    (Transcendence.Arith.Scl.Pack.atomP _p39))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹) ((1 : ℝ) / (↑(Params.q p) : ℝ)) false
                                    (nat_lit 1) (nat_lit 99)
                                    (Transcendence.Arith.Scl.Rules.Scale.right ((1 : ℝ) / (↑(Params.q p) : ℝ))
                                      (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.realNLe (Params.M p ^ (4 : ℕ) * ‖P‖)
                              ((1 : ℝ) / (↑(Params.q p) : ℝ) / (100 : ℝ)) h_1))))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (10 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                  (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (10 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (10 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p48)
                    (Transcendence.Arith.Scl.Pack.atomM _p47))
                  (Transcendence.Arith.Scl.Pack.atomP _p49)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (10 : ℕ)) ‖P‖).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (10 : ℕ)) ‖P‖).1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (10 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66))
                            (Transcendence.Arith.Scl.Pack.atomM _p67) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66))
                                  (Transcendence.Arith.Scl.Pack.atomP _p68)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p44))
                                      (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p44))
                                            (Transcendence.Arith.Scl.Pack.atomP _p46)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p46))
                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.q_lower p)))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p68))
                                (Transcendence.Arith.Scl.Pack.atomP _p67)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 1000) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                            (Eq.refl true))
                          (Params.M_lower p)))
                      (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                          (Params.M p ^ (4 : ℕ) * ‖P‖) Transcendence.Arith.Scl.RealTerm.zero
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹) (Params.M p ^ (4 : ℕ) * ‖P‖)
                            (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                              ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38)) _p40
                              (nat_lit 99)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                  ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38)) _p42
                                  (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)⁻¹ ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                    ((Transcendence.Arith.Scl.Rules.inv_rules true (↑(Params.q p) : ℝ)).2.2.2.1
                                      (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1)
                                    (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                      (↑(Params.q p) : ℝ)⁻¹
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                        (↑(Params.q p) : ℝ)⁻¹ false (nat_lit 1) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑(Params.q p) : ℝ)⁻¹ false
                                          (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev ((1 : ℝ) * (↑(Params.q p) : ℝ)⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                    ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Pack.atomM _p41)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                    (Transcendence.Arith.Scl.Pack.atomP _p39))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((1 : ℝ) / (↑(Params.q p) : ℝ) * (100 : ℝ)⁻¹) ((1 : ℝ) / (↑(Params.q p) : ℝ)) false
                                    (nat_lit 1) (nat_lit 99)
                                    (Transcendence.Arith.Scl.Rules.Scale.right ((1 : ℝ) / (↑(Params.q p) : ℝ))
                                      (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.realNLe (Params.M p ^ (4 : ℕ) * ‖P‖)
                              ((1 : ℝ) / (↑(Params.q p) : ℝ) / (100 : ℝ)) h_1)))))))))))))
    (Eq.refl true)
)

lemma tiny_letter {P : Plane} (h : p.Z * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ δ p := by
  exact (
Classical.byContradiction
  fun
    (h_1 :
      ¬Params.M p ^ (4 : ℕ) * ‖P‖ ≤
          (1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) / (100 : ℝ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1722184592));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
      _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (100 : ℝ)⁻¹))
      _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
      _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖P‖) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖)) _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ))) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
      _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
      _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p22;
  let _p24 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
      _p23;
  let _p25 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
      _p24;
  let _p26 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
      _p25;
  let _p27 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p27;
  let _p29 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) _p28;
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))) _p29;
  let _p31 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p30;
  let _p32 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p31;
  let _p33 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))) _p32;
  let _p34 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))) _p33;
  let _p35 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.full _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.tail _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.tail _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.tail _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.tail _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.tail _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.tail _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.tail _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.tail _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
  let _p66 := Transcendence.Arith.Scl.Pack.tail _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.tail _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.tail _p68;
  let _p70 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p71 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (100 : ℝ)⁻¹) _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.full _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.atomM _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.tail _p72;
  let _p75 := Transcendence.Arith.Scl.Pack.atomP _p74;
  let _p76 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) * (↑(Params.q p) : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
  let _p77 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.full _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.tail _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.atomM _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.atomP _p78;
  let _p82 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p83 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p82;
  let _p84 := Transcendence.Arith.Scl.Pack.full _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.tail _p84;
  let _p86 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p87 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.full _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.tail _p88;
  let _p90 := Transcendence.Arith.Scl.Pack.tail _p69;
  let _p91 := Transcendence.Arith.Scl.Pack.tail _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.tail _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.tail _p92;
  let _p94 := Transcendence.Arith.Scl.Pack.atomP _p51;
  let _p95 := Transcendence.Arith.Scl.Pack.atomP _p42;
  let _p96 := Transcendence.Arith.Scl.Pack.atomP _p41;
  let _p97 := Transcendence.Arith.Scl.Pack.atomM _p67;
  let _p98 := Transcendence.Arith.Scl.Pack.atomM _p42;
  let _p99 := Transcendence.Arith.Scl.Pack.atomM _p41;
  let _p100 := Transcendence.Arith.Scl.Pack.atomP _p45;
  let _p101 := Transcendence.Arith.Scl.Pack.atomM _p45;
  let _p102 := Transcendence.Arith.Scl.Pack.atomP _p52;
  let _p103 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p104 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p103;
  let _p105 := Transcendence.Arith.Scl.Pack.full _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.tail _p105;
  let _p107 := Transcendence.Arith.Scl.Pack.atomP _p50;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                      (100 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.Pack.atomM _p69) (Transcendence.Arith.Scl.Pack.atomP _p56)
                  (Transcendence.Arith.Scl.liftLt true
                    ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                      (100 : ℝ)⁻¹)
                    (Params.M p ^ (4 : ℕ) * ‖P‖)
                    (Transcendence.Arith.Scl.Asym.realNLe (Params.M p ^ (4 : ℕ) * ‖P‖)
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) /
                        (100 : ℝ))
                      h_1)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                        (100 : ℝ)⁻¹)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p71)) _p73 (nat_lit 99)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p71)) _p75
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((Transcendence.Arith.Scl.Rules.inv_rules true
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                              ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77)) _p80
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77))
                                        _p81
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p83))
                                            (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p85)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p85))
                                                (Transcendence.Arith.Scl.Pack.atomP _p84)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.lower p).1))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                        (Transcendence.Arith.Scl.Pack.atomM _p78))
                                      (Transcendence.Arith.Scl.Pack.atomP _p79)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                          (nat_lit 10) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                        (↑(Params.B p) : ℝ)).1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p87))
                                        (Transcendence.Arith.Scl.Pack.atomM _p88) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.m p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p87))
                                              (Transcendence.Arith.Scl.Pack.atomP _p89)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                  ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                          (500 : ℕ) (Eq.refl true)).2.1
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                      (↑(Params.B p) : ℝ)
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                        (↑(Params.q p) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroP
                                                            (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                          (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p85)
                                                                Transcendence.Arith.Scl.Rules.one_rule))
                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                                (1 : ℝ))
                                                              (↑(1000000 : ℕ) : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                (nat_lit 1000000)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p85))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p84)
                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                                (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                  (1000000 : ℕ)))))
                                                          (Eq.refl true))
                                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                          (Params.lower p).1))
                                                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                        (Params.lower p).2.1)))
                                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                  (Params.m p) (Params.lower p).2.2.1))))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                              (Transcendence.Arith.Scl.Pack.atomM _p89))
                                            (Transcendence.Arith.Scl.Pack.atomP _p88)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                              (nat_lit 4) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                          (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                (Transcendence.Arith.Scl.Pack.atomP _p85)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p85))
                                              (Transcendence.Arith.Scl.Pack.atomP _p84)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                false (nat_lit 1000000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                          (Params.lower p).1))
                                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                        (Params.lower p).2.1)))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                    (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                            (Transcendence.Arith.Scl.RealTerm.eqGe
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                (nat_lit 1) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (100 : ℝ)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p74)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) (Transcendence.Arith.Scl.Pack.atomP _p72))
                          (Transcendence.Arith.Scl.Rules.Scale.linear
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (100 : ℝ)⁻¹)
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                            false (nat_lit 1) (nat_lit 99)
                            (Transcendence.Arith.Scl.Rules.Scale.right
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                              (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 150865137)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                  (Transcendence.Arith.Scl.Pack.atomP _p92) Transcendence.Arith.Scl.Rules.one_rule)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                  Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p90)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                  (Transcendence.Arith.Scl.Rules.log_one_rule true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 150865137)
                (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p92) (Transcendence.Arith.Scl.Pack.atomP _p67)
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15103)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p53) (Transcendence.Arith.Scl.Pack.atomP _p93)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)))
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)) (nat_lit 60)
                    (Transcendence.Arith.Scl.Pack.atomM _p54))
                  (Transcendence.Arith.Scl.Pack.atomP _p58)
                  (Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                          (Eq.refl true)).2.2.1)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15103)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500)
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (nat_lit 500) (Transcendence.Arith.Scl.Pack.atomM _p52))
                  (Transcendence.Arith.Scl.Pack.atomP _p53)
                  (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                    (Transcendence.Arith.Scl.Rules.L true
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                    (Transcendence.Arith.Scl.Pack.atomM _p49) (Transcendence.Arith.Scl.Pack.atomP _p68)
                    (Transcendence.Arith.Scl.Rules.compareEq true
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                      (Transcendence.Arith.Scl.Rules.Scale.linear
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                        (nat_lit 1) (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                          (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                    (Transcendence.Arith.Scl.Pack.atomM _p55) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p94)
                    (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.1))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p48))
                  (Transcendence.Arith.Scl.Pack.atomP _p49)
                  (Transcendence.Arith.Scl.Rules.inv_rules true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p46) (Transcendence.Arith.Scl.Pack.atomP _p43)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p44)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p95) _p96)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 45436671)
                  (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p97 _p95
                    (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 177488)
                  (Transcendence.Arith.Scl.Pack.ofLE
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                      _p97)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p96)
                    (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                        (nat_lit 595) (Eq.refl true) (Eq.refl true)).1)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p43) (Transcendence.Arith.Scl.Pack.atomP _p40)
                  (Transcendence.Arith.Scl.Rules.compareEq true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                    ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                    (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Params.B p) : ℝ) (↑((4 : ℕ) * Params.m p) : ℝ)
                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                      ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                      (Transcendence.Arith.Scl.Monomial.Proof.join ((↑(Params.B p) : ℝ) * (↑((4 : ℕ) * Params.m p) : ℝ))
                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                        ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                        (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.B p) : ℝ) (↑((4 : ℕ) * Params.m p) : ℝ)
                          ((↑(Params.B p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                          ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.B p) : ℝ) (1 : ℝ)
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                            (Transcendence.Arith.Scl.Monomial.Proof.left ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))
                        (Transcendence.Arith.Scl.Monomial.Proof.merge (↑((4 : ℕ) * Params.m p) : ℝ) (↑(Params.B p) : ℝ)
                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) ((↑(Params.B p) : ℝ) * (1 : ℝ))
                          ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.takeR (↑(Params.B p) : ℝ)
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) (1 : ℝ) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                            (Transcendence.Arith.Scl.Monomial.Proof.right ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))))
                      (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p38) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p95)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2)
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7565823)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p66)
                  (Transcendence.Arith.Scl.Pack.atomP _p37)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 7565823)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.addM
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6) _p98)
                      (Transcendence.Arith.Scl.Pack.atomM _p63))
                    (Transcendence.Arith.Scl.Pack.atomP _p66)
                    (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                      (nat_lit 15625) (Eq.refl true) (Eq.refl true))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 14335)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.addM
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3) _p98)
                      (Transcendence.Arith.Scl.Pack.atomM _p62))
                    (Transcendence.Arith.Scl.Pack.atomP _p65)
                    (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                      (nat_lit 125) (Eq.refl true) (Eq.refl true)))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100))
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomP _p61))
                  (Transcendence.Arith.Scl.Pack.atomP _p64)
                  (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 100))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7565823)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6) _p99)
                  (Transcendence.Arith.Scl.Pack.atomP _p63)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 14335)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3) _p99)
                  (Transcendence.Arith.Scl.Pack.atomP _p62)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p61)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p95)
                    (Transcendence.Arith.Scl.Pack.atomP _p60))
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                    (Eq.refl true) (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p60) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p96)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7565823)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p37)
                  _p100
                  (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                      (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                            (Transcendence.Arith.Scl.Pack.atomP _p85) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                            (Transcendence.Arith.Scl.Pack.atomM _p85))
                          (Transcendence.Arith.Scl.Pack.atomP _p84)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                            (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                      (Eq.refl true))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7551743)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p101 _p102
                  (Transcendence.Arith.Scl.liftLe true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                        (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                              (Transcendence.Arith.Scl.Pack.atomP _p85) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p85))
                            (Transcendence.Arith.Scl.Pack.atomP _p84)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 14335)
                  (Transcendence.Arith.Scl.Pack.ofLE
                    (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p91) _p94
                    (Transcendence.Arith.Scl.liftLe true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                      (Params.lower p).2.2.2
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p104))
                        (Transcendence.Arith.Scl.Pack.atomM _p105) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p104))
                              (Transcendence.Arith.Scl.Pack.atomP _p106)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                  (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                                        (Transcendence.Arith.Scl.Pack.atomP _p85)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p85))
                                      (Transcendence.Arith.Scl.Pack.atomP _p84)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                        (nat_lit 1000000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                            ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                              (Transcendence.Arith.Scl.Pack.atomM _p106))
                            (Transcendence.Arith.Scl.Pack.atomP _p105)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                              (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.atomM _p47)
                    (Transcendence.Arith.Scl.Pack.addP _p100 (Transcendence.Arith.Scl.Pack.atomP _p44))
                    ((Transcendence.Arith.Scl.Rules.Scale.lift true ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                          false (nat_lit 10) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 10)
                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                          (Eq.refl true)).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                        (↑(Params.q p) : ℝ)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                          (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                                (Transcendence.Arith.Scl.Pack.atomP _p85) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                (Transcendence.Arith.Scl.Pack.atomM _p85))
                              (Transcendence.Arith.Scl.Pack.atomP _p84)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 14335)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p101
                    (Transcendence.Arith.Scl.Pack.atomM _p65))
                  (Transcendence.Arith.Scl.Pack.atomP _p91)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                        false (nat_lit 1000) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 1000)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                        (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                              (Transcendence.Arith.Scl.Pack.atomP _p85) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p85))
                            (Transcendence.Arith.Scl.Pack.atomP _p84)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15103)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p93)
                  _p107
                  (Transcendence.Arith.Scl.liftLe true (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p) (Params.lower p).2.2.1)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                      ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                          (↑(Params.B p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                            (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                              (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                                    (Transcendence.Arith.Scl.Pack.atomP _p85) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p85))
                                  (Transcendence.Arith.Scl.Pack.atomP _p84)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p39)
                  (Transcendence.Arith.Scl.Pack.addP _p107 (Transcendence.Arith.Scl.Pack.atomP _p38))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false (nat_lit 4)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (↑(Params.B p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                                      (Transcendence.Arith.Scl.Pack.atomP _p85) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p85))
                                    (Transcendence.Arith.Scl.Pack.atomP _p84)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                        (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                      (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                        (Params.lower p).2.2.1)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                      (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                    (Transcendence.Arith.Scl.Pack.atomM _p56)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p55)
                      (Transcendence.Arith.Scl.Pack.atomP _p57))
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2.2.2.2.2.2.2.2.1
                      (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                          (100 : ℝ)⁻¹)
                        (Params.M p ^ (4 : ℕ) * ‖P‖)
                        (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (100 : ℝ)⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p71)) _p73
                          (nat_lit 99)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p71)) _p75
                              (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((Transcendence.Arith.Scl.Rules.inv_rules true
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.2.2.1
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.1
                                    (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                      _p80 (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(Params.q p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p77))
                                            _p81 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                            (Transcendence.Arith.Scl.Pack.atomM _p78))
                                          (Transcendence.Arith.Scl.Pack.atomP _p79)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                              (nat_lit 10) (nat_lit 1)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Rules.nat_rules ((4 : ℕ) * Params.m p * Params.B p)).1))
                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    false (nat_lit 1) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                  (100 : ℝ)⁻¹))
                              (Transcendence.Arith.Scl.Pack.atomM _p74)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                (Transcendence.Arith.Scl.Pack.atomP _p72))
                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                  (100 : ℝ)⁻¹)
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                false (nat_lit 1) (nat_lit 99)
                                (Transcendence.Arith.Scl.Rules.Scale.right
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                  (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                                  (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.Asym.realNLe (Params.M p ^ (4 : ℕ) * ‖P‖)
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) /
                            (100 : ℝ))
                          h_1)))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 15359)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
                    (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p50)
                      (Transcendence.Arith.Scl.Pack.atomM _p51))
                    (Transcendence.Arith.Scl.Pack.atomP _p54)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                                              (Params.M p)).2.2.2.2.2.2.2.2.2.2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                    (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                (↑(Params.B p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                    (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                                          (Transcendence.Arith.Scl.Pack.atomP _p85)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p85))
                                        (Transcendence.Arith.Scl.Pack.atomP _p84)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                            (Params.lower p).2.2.1))
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p104))
                            (Transcendence.Arith.Scl.Pack.atomM _p105) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p104))
                                  (Transcendence.Arith.Scl.Pack.atomP _p106)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                      (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p83))
                                            (Transcendence.Arith.Scl.Pack.atomP _p85)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p85))
                                          (Transcendence.Arith.Scl.Pack.atomP _p84)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.lower p).1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p106))
                                (Transcendence.Arith.Scl.Pack.atomP _p105)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 1000) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                            (Eq.refl true))
                          (Params.lower p).2.2.2))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p40)
                  (Transcendence.Arith.Scl.Pack.addP _p102 (Transcendence.Arith.Scl.Pack.atomP _p39))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                        (↑(Params.B p) : ℝ)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                          (↑(Params.q p) : ℝ)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                            (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                                  (Transcendence.Arith.Scl.Pack.atomP _p85) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p85))
                                (Transcendence.Arith.Scl.Pack.atomP _p84)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p87))
                        (Transcendence.Arith.Scl.Pack.atomM _p88) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p87))
                              (Transcendence.Arith.Scl.Pack.atomP _p89)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                  ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                          (Eq.refl true)).2.1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                          (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                (Transcendence.Arith.Scl.Pack.atomP _p85)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p85))
                                              (Transcendence.Arith.Scl.Pack.atomP _p84)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                false (nat_lit 1000000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                          (Params.lower p).1))
                                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                        (Params.lower p).2.1)))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                  (Params.lower p).2.2.1))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                              (Transcendence.Arith.Scl.Pack.atomM _p89))
                            (Transcendence.Arith.Scl.Pack.atomP _p88)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                              (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                        (Eq.refl true))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p59)
                  (Transcendence.Arith.Scl.Pack.atomP _p90)
                  (Transcendence.Arith.Scl.liftLe true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) (1 : ℝ) h
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                          ‖P‖).1
                      ((Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                              (Eq.refl true)).2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                              ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                      (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                      (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p83))
                                            (Transcendence.Arith.Scl.Pack.atomP _p85)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p85))
                                          (Transcendence.Arith.Scl.Pack.atomP _p84)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                  (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                              (Params.lower p).2.2.1))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p104))
                              (Transcendence.Arith.Scl.Pack.atomM _p105) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p104))
                                    (Transcendence.Arith.Scl.Pack.atomP _p106)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                        (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p83))
                                              (Transcendence.Arith.Scl.Pack.atomP _p85)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p85))
                                            (Transcendence.Arith.Scl.Pack.atomP _p84)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                              false (nat_lit 1000000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                        (Params.lower p).1))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                  ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p106))
                                  (Transcendence.Arith.Scl.Pack.atomP _p105)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                      (nat_lit 1000) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                              (Eq.refl true))
                            (Params.lower p).2.2.2)))
                      (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                          (Params.M p ^ (4 : ℕ) * ‖P‖) Transcendence.Arith.Scl.RealTerm.zero
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (100 : ℝ)⁻¹)
                            (Params.M p ^ (4 : ℕ) * ‖P‖)
                            (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (100 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p71)) _p73
                              (nat_lit 99)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p71)) _p75
                                  (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.2.2.1
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.1
                                        (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                          _p80 (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                _p81 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                                (Transcendence.Arith.Scl.Pack.atomM _p78))
                                              (Transcendence.Arith.Scl.Pack.atomP _p79)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false (nat_lit 10)
                                                (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                  false (nat_lit 10) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Rules.nat_rules
                                            ((4 : ℕ) * Params.m p * Params.B p)).1))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        false (nat_lit 1) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                          false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                      (100 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Pack.atomM _p74)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                    (Transcendence.Arith.Scl.Pack.atomP _p72))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                      (100 : ℝ)⁻¹)
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                    false (nat_lit 1) (nat_lit 99)
                                    (Transcendence.Arith.Scl.Rules.Scale.right
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                      (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.realNLe (Params.M p ^ (4 : ℕ) * ‖P‖)
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) /
                                (100 : ℝ))
                              h_1)))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p58)
                    (Transcendence.Arith.Scl.Pack.atomM _p57))
                  (Transcendence.Arith.Scl.Pack.atomP _p59)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                                            ‖P‖).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                          ‖P‖).1
                      ((Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                              (Eq.refl true)).2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                              ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                      (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                      (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p83))
                                            (Transcendence.Arith.Scl.Pack.atomP _p85)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p85))
                                          (Transcendence.Arith.Scl.Pack.atomP _p84)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                  (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                              (Params.lower p).2.2.1))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p104))
                              (Transcendence.Arith.Scl.Pack.atomM _p105) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p104))
                                    (Transcendence.Arith.Scl.Pack.atomP _p106)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                        (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p83))
                                              (Transcendence.Arith.Scl.Pack.atomP _p85)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p85))
                                            (Transcendence.Arith.Scl.Pack.atomP _p84)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                              false (nat_lit 1000000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                        (Params.lower p).1))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                  ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p106))
                                  (Transcendence.Arith.Scl.Pack.atomP _p105)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                      (nat_lit 1000) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                              (Eq.refl true))
                            (Params.lower p).2.2.2)))
                      (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                          (Params.M p ^ (4 : ℕ) * ‖P‖) Transcendence.Arith.Scl.RealTerm.zero
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (100 : ℝ)⁻¹)
                            (Params.M p ^ (4 : ℕ) * ‖P‖)
                            (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (100 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p71)) _p73
                              (nat_lit 99)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p71)) _p75
                                  (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.2.2.1
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.1
                                        (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77))
                                          _p80 (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p77))
                                                _p81 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                                (Transcendence.Arith.Scl.Pack.atomM _p78))
                                              (Transcendence.Arith.Scl.Pack.atomP _p79)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false (nat_lit 10)
                                                (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                  false (nat_lit 10) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Rules.nat_rules
                                            ((4 : ℕ) * Params.m p * Params.B p)).1))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        false (nat_lit 1) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                          false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                      (100 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Pack.atomM _p74)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                    (Transcendence.Arith.Scl.Pack.atomP _p72))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                      (100 : ℝ)⁻¹)
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                    false (nat_lit 1) (nat_lit 99)
                                    (Transcendence.Arith.Scl.Rules.Scale.right
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                      (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.realNLe (Params.M p ^ (4 : ℕ) * ‖P‖)
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) /
                                (100 : ℝ))
                              h_1))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomM _p48)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p47)
                      (Transcendence.Arith.Scl.Pack.atomP _p46))
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77)) _p80
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77)) _p81
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                    (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                                          (Transcendence.Arith.Scl.Pack.atomP _p85)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p85))
                                        (Transcendence.Arith.Scl.Pack.atomP _p84)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                (Transcendence.Arith.Scl.Pack.atomM _p78))
                              (Transcendence.Arith.Scl.Pack.atomP _p79)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                  (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                (↑(Params.B p) : ℝ)).1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p87))
                                (Transcendence.Arith.Scl.Pack.atomM _p88) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.m p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p87))
                                      (Transcendence.Arith.Scl.Pack.atomP _p89)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                          ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                  (Eq.refl true)).2.1
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p85)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                      (↑(1000000 : ℕ) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p85))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p84)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                        (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                  (Eq.refl true))
                                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                  (Params.lower p).1))
                                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                (Params.lower p).2.1)))
                                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                            (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                          (Params.lower p).2.2.1))))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Pack.atomM _p89))
                                    (Transcendence.Arith.Scl.Pack.atomP _p88)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                        (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                              (↑(Params.B p) : ℝ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                  (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p83))
                                        (Transcendence.Arith.Scl.Pack.atomP _p85)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p85))
                                      (Transcendence.Arith.Scl.Pack.atomP _p84)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                        (nat_lit 1000000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100)))
                    (Transcendence.Arith.Scl.Rules.L true
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                        (100 : ℝ)⁻¹))
                    (Transcendence.Arith.Scl.Pack.addM
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 100))
                      (Transcendence.Arith.Scl.Pack.atomM _p68) (Transcendence.Arith.Scl.Pack.atomM _p64))
                    (Transcendence.Arith.Scl.Pack.atomP _p69)
                    ((Transcendence.Arith.Scl.Rules.Scale.lift true
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (100 : ℝ)⁻¹)
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                          false (nat_lit 1) (nat_lit 100)
                          (Transcendence.Arith.Scl.Rules.Scale.right
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                            (100 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 100)
                            (Transcendence.Arith.Scl.Rules.Scale.inv (100 : ℝ) false (nat_lit 100) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))
                          (Eq.refl true)).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((Transcendence.Arith.Scl.Rules.inv_rules true
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                          ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p77)) _p80
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p77)) _p81
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                        (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p83))
                                              (Transcendence.Arith.Scl.Pack.atomP _p85)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p85))
                                            (Transcendence.Arith.Scl.Pack.atomP _p84)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                              false (nat_lit 1000000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                        (Params.lower p).1))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                    (Transcendence.Arith.Scl.Pack.atomM _p78))
                                  (Transcendence.Arith.Scl.Pack.atomP _p79)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                      (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                              ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                    (↑(Params.B p) : ℝ)).1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p87))
                                    (Transcendence.Arith.Scl.Pack.atomM _p88) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.m p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p87))
                                          (Transcendence.Arith.Scl.Pack.atomP _p89)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                              ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                      (Eq.refl true)).2.1
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p83))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p85)
                                                            Transcendence.Arith.Scl.Rules.one_rule))
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                            (1 : ℝ))
                                                          (↑(1000000 : ℕ) : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p85))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p84)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                            (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                            (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                      (Eq.refl true))
                                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                      (Params.lower p).1))
                                                  (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                    (Params.lower p).2.1)))
                                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                            (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                              (Params.lower p).2.2.1))))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                          (Transcendence.Arith.Scl.Pack.atomM _p89))
                                        (Transcendence.Arith.Scl.Pack.atomP _p88)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false (nat_lit 4)
                                          (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                            false (nat_lit 4) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                    (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p83))
                                      (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p83))
                                            (Transcendence.Arith.Scl.Pack.atomP _p85)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p85))
                                          (Transcendence.Arith.Scl.Pack.atomP _p84)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                  (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                        (Transcendence.Arith.Scl.RealTerm.eqGe
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                          (Transcendence.Arith.Scl.Rules.Scale.linear
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                            (nat_lit 1) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                              (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))))))))
    (Eq.refl true)
)

lemma anchor_forward {P : Plane} (hy : c.Anchor P) : c.Forward 0 P := by
  have hr := (rates p).1
  have hl : 0 < L' p ∧ L' p ≤ 1 := by
    unfold L'
    constructor <;> linarith only [rates p]
  simp only [Forward, Nat.cast_zero, zero_mul, sub_zero]
  rcases hy with hy | hy
  · -- Here ell ≤ (1 + ρ²) s. Use (L') (1 + ρ²) ≤ 1.
    have hl' : L' p * (1 + ρ p ^ 2) ≤ 1 := by
      unfold L'
      have := mul_le_mul_of_nonneg_left (rates p).2.1 hr.le
      linarith only [this, pow_nonneg hr.le 3, hr]
    unfold lag
    have := mul_le_mul_of_nonneg_left (c.ell_anchor hy).2 hl.1.le
    linarith only [this, mul_le_mul_of_nonneg_right hl' hy.1.le, hr]
  · exact neg_le_of_abs_le ((c.tiny (tiny_anchor hy)).2.2 _ (by rw [abs_of_pos hl.1]; linarith))

lemma anchor_interior {P : Plane} (hy : c.Anchor P) (ht : c.Target 0 P) :
    c.Iy.interior P := by
  rcases hy with hy | hy
  · exact hy
  · have he := le_of_abs_le (c.tiny (tiny_anchor hy)).2.1
    have hlow : 0.8 ≤ c.ell P := by simpa using ht.1
    linarith only [hlow, he, rates p]

lemma endpoint_target {P : Plane} (hs : P 0 ∈ Set.Icc 0.9 1.1) (hw : c.Iw.interior P) :
    c.Target (2 * p.k) P := by
  have he : 0.85 ≤ c.ell P := by
    apply le_trans _ (c.ell_output hw)
    refine le_trans (b := (0.99 : ℝ) * 0.9) (by norm_num) ?_
    exact mul_le_mul (by linarith only [rates p]) hs.1 (by norm_num) (by linarith only [rates p])
  have herr := (cum_slack p le_rfl).2
  refine ⟨by linarith only [he, herr, rates p], by linarith only [hs.2, herr, rates p], ?_⟩
  have hm := ((c.interior_output_iff hw.1).mp hw).2
  have hgap : ρ p / 2 ≤ H p - c.closeTime := by linarith only [c.output_times, rates p]
  have hr := (rates p).1
  have h := mul_le_mul hgap he (by norm_num) (by linarith only [hgap, hr])
  unfold lag
  linarith only [hm, h, hr, herr]

/-- In a transition, a letter can only increase `s` and `lag`, and decrease
`ell`, up to our one-step slack. -/
lemma letter_geometry {Q : Plane} (hq : c.Letter Q) :
    -δ p ≤ Q 0 ∧ c.ell Q ≤ δ p ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 2,
      -δ p ≤ c.lag t Q ∧
      (Q 0 ≤ p.a / 4 → c.lag t Q ≤ p.a / 2) ∧
      (4 * p.b ≤ Q 0 → 4 * p.b ≤ c.lag t Q) := by
  rcases hq with hx | hx
  · have ⟨hlo, hhi⟩ := c.ell_bit hx
    have hd : 0 < δ p := by linarith only [rates p]
    have hs := hx.1
    refine ⟨(neg_nonpos.mpr hd.le).trans hs.le, hhi.trans hd.le, fun t ht ↦ ?_⟩
    have hlow : Q 0 ≤ c.lag t Q := by
      unfold lag
      linarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 hhi]
    refine ⟨(neg_nonpos.mpr hd.le).trans (hs.le.trans hlow), fun h ↦ ?_, fun h ↦ h.trans hlow⟩
    unfold lag
    have h1 : ρ p ^ 2 ≤ 1 / 2 := by nlinarith only [(rates p).1, (rates p).2.1]
    linarith only [hlo, h, mul_le_mul_of_nonneg_right h1 hs.le,
      mul_le_mul_of_nonpos_right ht.2 hhi]
  · obtain ⟨hs, he, ht⟩ := c.tiny (tiny_letter hx)
    refine ⟨neg_le_of_abs_le hs, le_of_abs_le he, fun t ht' ↦ ?_⟩
    specialize ht t (by rw [abs_of_nonneg ht'.1]; exact ht'.2)
    refine ⟨neg_le_of_abs_le ht, fun _ ↦
      (le_of_abs_le ht).trans (by linarith only [rates p]), fun h ↦ ?_⟩
    linarith only [le_of_abs_le hs, h, rates p]

lemma step {P Q : Plane} (hq : c.Letter Q) {n : ℕ} :
    (c.Forward n P → c.Forward (n + 1) (Q + P)) ∧
    (c.Target (n + 1) (Q + P) → c.Target n P) := by
  obtain ⟨hs, he, hlag⟩ := c.letter_geometry hq
  unfold Forward Target
  rw [c.lag_add, c.ell_add, c.lag_add]
  push_cast
  constructor
  · have hl : L' p ∈ Set.Icc (0 : ℝ) 2 := by
      unfold L'; constructor <;> linarith only [rates p]
    intro hf
    linarith only [(hlag _ hl).1, hf]
  · have hh : H p ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> linarith only [rates p]
    rintro ⟨hte, hts, htl⟩
    change Q 0 + P 0 ≤ _ at hts
    exact ⟨by linarith only [he, hte], by linarith only [hs, hts],
      by linarith only [htl, (hlag _ hh).1]⟩

/-- The two invariants together ensure `ell` remains in a bounded interval
away from zero, and the angular time `s / ell` remains in the time window. -/
lemma pin {P : Plane} {n : ℕ} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
      L p * c.ell P ≤ P 0 ∧ P 0 ≤ H p * c.ell P := by
  obtain ⟨he, hs, hlag⟩ := ht
  have herr := cum_slack p hn
  have he' : 0.8 ≤ c.ell P := by linarith only [he, herr.1]
  have hl : L p * c.ell P ≤ P 0 := by
    have hr := (rates p).1
    unfold L
    unfold Forward lag L' at hf
    linarith only [mul_le_mul_of_nonneg_left he' hr.le, hf, herr.2, hr]
  have he'' : 0.99 * c.ell P ≤ P 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [rates p]) (by linarith only [he'])) hl
  unfold lag at hlag
  exact ⟨⟨he', by linarith only [he'', hs, herr.1]⟩, hl, by linarith only [hlag, herr.1]⟩

end Frame

namespace Grid

variable {c : Frame p} (g : Grid c)

lemma anchor_time {P : Plane} {i : g.Bin}
    (hy : c.Anchor P) (ht : c.Target 0 P) (hi : P ∈ g.fan.cover i) :
    g.time i ≤ 1 := by
  obtain ⟨⟨he, -⟩, hl, hh⟩ := c.pin (by omega) (c.anchor_forward hy) ht
  have he' : 0 < c.ell P := by linarith only [he]
  have hlag := (g.lag_of_cover he' hi hl hh).1
  apply (mul_le_mul_iff_left₀ he').mp
  rw [one_mul]
  exact (sub_nonneg.mp hlag).trans (c.ell_anchor (c.anchor_interior hy ht)).1

lemma tracked {P : Plane} {n : ℕ} {i : g.Bin} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) (hi : P ∈ g.fan.cover i) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ p.a / 10 := by
  obtain ⟨he, hl, hh⟩ := c.pin hn hf ht
  have e := g.lag_of_cover (by linarith only [he.1]) hi hl hh
  refine ⟨he, e.1, e.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left he.2 (show 0 ≤ δ p by linarith only [rates p]), rates p]

/-- Displacement of a tracking transition. Comparing lag against the source
timestamp, the lag of the letter equals
`new lag + (displacement) * ell(target point) - old lag`.
Both tracking lags are close to zero; this gives speed comparison against
the horizontal momentum of the letter. -/
lemma speed {P Q : Plane} {n : ℕ} {i j : g.Bin} (hn : n < 2 * p.k)
    (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n + 1) (Q + P))
    (hj : P ∈ g.fan.cover j) (hi : Q + P ∈ g.fan.cover i) :
    (Q 0 ≤ p.a / 4 → g.time i - g.time j < p.a) ∧
    (4 * p.b ≤ Q 0 → p.b ≤ g.time i - g.time j) := by
  have hp := (g.tracked hn.le hf ((c.step hq).2 ht) hj).2
  have hr := g.tracked hn ((c.step hq).1 hf) ht hi
  have htime : g.time j ∈ Set.Icc (0 : ℝ) 2 := by
    constructor <;> linarith only [g.time_bounds j, rates p]
  have hl := ((c.letter_geometry hq).2.2 _ htime).2
  have hid := c.lag_sep (g.time j) (g.time i) (Q + P)
  rw [c.lag_add] at hid
  have he : 0 < c.ell (Q + P) := by linarith only [hr.1.1]
  constructor
  · intro hs
    apply (mul_lt_mul_iff_left₀ he).mp
    have ha := (rates p).2.2.1
    linarith only [hid, hl.1 hs, hp.2, hr.2.1, ha, mul_le_mul_of_nonneg_left hr.1.1 ha.le]
  · intro hs
    apply (mul_le_mul_iff_left₀ he).mp
    have hb : 0 ≤ p.b := by linarith only [rates p]
    linarith only [hid, hl.2 hs, hp.1, hr.2.2, rates p, mul_le_mul_of_nonneg_left hr.1.2 hb]

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
