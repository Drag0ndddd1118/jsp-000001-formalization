module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.BinGeometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Geometry of the horizontal fraction test

For separated bins the ratio used in Definition t:retention is stable:
if some triple in the bins is good, every other triple satisfies the
same estimate with twice the tolerance. As a consequence, when two
input momenta in those sectors (also allowing very small inputs) sum to a
momentum in the retained output sector, each factor receives nearly the
desired horizontal momentum. We give an absolute error estimate when the
total horizontal momentum is bounded.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}

theorem gap (hx : x.AcceptX) (hy : y.AcceptY) (ha : a ∈ x.I) (hb : b ∈ y.I) :
    p.g ≤ b - a := by
  linarith only [ha.2, hx.2, hy.2, hb.1, p.g_pos]

theorem Retain.regX (h : x.Retain y w n) : x.reg := h.1.1
theorem Retain.regY (h : x.Retain y w n) : y.reg := h.2.1.1
theorem Retain.regW (h : x.Retain y w n) : w.reg := h.2.2.1

/-- Stability over a triple of slope bins. -/
theorem Retain.stable (h : x.Retain y w n)
    (ha : a ∈ x.I) (hb : b ∈ y.I) (hc : c ∈ w.I) :
    |(b - c) / (b - a) - 1 / n| ≤ 2 * p.chi := by
  obtain ⟨a', ha', b', hb', c', hc', hfrac⟩ := h.2.2.2
  have hab := gap h.1 h.2.1 ha hb
  have hab_pos := lt_of_lt_of_le p.g_pos hab
  -- The witnessed ratio is bounded.
  let r := (b' - c') / (b' - a')
  change |r - 1 / n| ≤ _ at hfrac
  have hr : |r| ≤ 2 := by
    have hn : |(1 : ℝ) / n| ≤ 1 := by
      rcases n with _ | n
      · simp
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have := abs_sub_le r (1 / n) 0
    rw [sub_zero, sub_zero] at this
    linarith only [this, hfrac, hn, show p.chi ≤ 1 by exact (
Classical.byContradiction fun (h : ¬(B p ^ (12 : ℕ))⁻¹ ≤ (1 : ℝ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 100));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.full _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.tail _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.full _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.tail _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.full _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 11)
          (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (B p))
            (Transcendence.Arith.Scl.Pack.atomM _p5) (Transcendence.Arith.Scl.Pack.atomP _p3)
            (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
              (Transcendence.Arith.Scl.Rules.L true (B p))
              (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
                (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
                (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑(k p) : ℝ)
                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p) (k_ge p))
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p7))
                    (Transcendence.Arith.Scl.Pack.atomM _p8) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p7))
                          (Transcendence.Arith.Scl.Pack.atomP _p9) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                        (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p9))
                        (Transcendence.Arith.Scl.Pack.atomP _p8)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.liftLe true (↑(k p) : ℝ) (B p) (k_le p)
                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑(k p) : ℝ)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p7))
                    (Transcendence.Arith.Scl.Pack.atomM _p8) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p7))
                          (Transcendence.Arith.Scl.Pack.atomP _p9) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                        (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p9))
                        (Transcendence.Arith.Scl.Pack.atomP _p8)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                    (Eq.refl true))
                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p) (k_ge p)))))))
        (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ)))
          Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p4)
          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p2))
          (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ)))
            Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomP _p12)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11)) (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11))
                (Transcendence.Arith.Scl.Pack.atomP _p13)
                (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                  (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                    Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Rules.log_one_rule true))
                  (Transcendence.Arith.Scl.liftLt true (1 : ℝ) (B p ^ (12 : ℕ))⁻¹
                    (Transcendence.Arith.Scl.Asym.realNLe (B p ^ (12 : ℕ))⁻¹ (1 : ℝ) h)
                    Transcendence.Arith.Scl.Rules.one_rule)))
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p13) (Transcendence.Arith.Scl.Pack.atomM _p12)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).1))
            (Eq.refl true))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 11)
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2))
            (Transcendence.Arith.Scl.Pack.atomP _p5) Transcendence.Arith.Scl.Rules.one_rule))
        (Transcendence.Arith.Scl.Pack.ofEqRev
          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (Transcendence.Arith.Scl.Rules.L true (B p)))
          (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ)))
          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 12)
            (Transcendence.Arith.Scl.Pack.atomM _p3))
          (Transcendence.Arith.Scl.Pack.atomP _p4)
          (Transcendence.Arith.Scl.Rules.npowLit true (B p) (12 : ℕ) (Eq.refl true)).2.2.1)))
    (Eq.refl true)
)]
  have hr_eq : r * (b' - a') = b' - c' :=
    div_mul_cancel₀ _ (lt_of_lt_of_le p.g_pos (gap h.1 h.2.1 ha' hb')).ne'
  -- Perturbation moves three slopes by at most the mesh width.
  have hm : |(b - c) / (b - a) - r| ≤ p.chi := by
    rw [div_sub' hab_pos.ne',
      show b - c - (b - a) * r = (b - b') - (c - c') - r * ((b - b') - (a - a')) by
        linarith only [hr_eq]]
    rw [abs_div, abs_of_pos hab_pos]
    have hnum : |(b - b') - (c - c') - r * ((b - b') - (a - a'))| ≤
        (p.wf + p.wf) + 2 * (p.wf + p.wf) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans (add_le_add (h.regY.dist_le hb hb') (h.regW.dist_le hc hc'))
      rw [abs_mul]
      exact mul_le_mul hr ((abs_sub _ _).trans
        (add_le_add (h.regY.dist_le hb hb') (h.regX.dist_le ha ha')))
        (abs_nonneg _) (by norm_num)
    exact (div_le_div₀ ((abs_nonneg _).trans hnum) hnum p.g_pos hab).trans (by exact (
Classical.byContradiction
  fun
    (h :
      ¬((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ + (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) /
            (B p ^ (200 : ℕ))⁻¹ ≤
          (B p ^ (12 : ℕ))⁻¹) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 215344));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹⁻¹) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.full _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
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
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.atomM _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p33 := Transcendence.Arith.Scl.Pack.atomP _p30;
  let _p34 := Transcendence.Arith.Scl.Pack.atomP _p20;
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p36 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.full _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 192));
  let _p40 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (12 : ℕ))⁻¹ _p39;
  let _p41 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ + (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
        (B p ^ (200 : ℕ))⁻¹⁻¹)
      _p40;
  let _p42 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) _p41;
  let _p43 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))) _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.full _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.atomP _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p47;
  let _p50 := Transcendence.Arith.Scl.Pack.atomP _p45;
  let _p51 := Transcendence.Arith.Scl.Pack.atomP _p49;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 18)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p31)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p22))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 16053)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                (Transcendence.Arith.Scl.Pack.atomP _p32) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 16053)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p32) _p33
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p24))
                (Transcendence.Arith.Scl.Pack.atomP _p26)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).1))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p24) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 12) _p34)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (12 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹))
                (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.atomM _p19)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))⁻¹).1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p18))
                (Transcendence.Arith.Scl.Pack.atomP _p19)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p17) (Transcendence.Arith.Scl.Pack.atomM _p16)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))).1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p18) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 200) _p34)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 250)
                  (Transcendence.Arith.Scl.Pack.atomM _p20))
                (Transcendence.Arith.Scl.Pack.atomP _p16)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (250 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 4863)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p31
                (Transcendence.Arith.Scl.Pack.atomP _p28) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1215)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p25)
                (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1215)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p28))
                  (Transcendence.Arith.Scl.Pack.atomM _p23))
                (Transcendence.Arith.Scl.Pack.atomP _p25)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1215)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p22))
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                  (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1215)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p27) _p34
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                    (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                          (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p38))
                        (Transcendence.Arith.Scl.Pack.atomP _p37)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹⁻¹)
                    (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p29)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p21)
                    (Transcendence.Arith.Scl.Pack.atomP _p17))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (200 : ℕ))⁻¹⁻¹
                                            (B p ^ (250 : ℕ))⁻¹).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (200 : ℕ))⁻¹⁻¹ (B p ^ (250 : ℕ))⁻¹).1
                      (Transcendence.Arith.Scl.RealTerm.notLe (B p ^ (200 : ℕ))⁻¹⁻¹
                        Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revEq
                          (Transcendence.Arith.Scl.RealTerm.le (B p ^ (200 : ℕ))⁻¹⁻¹
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                              (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                            (B p ^ (200 : ℕ))⁻¹⁻¹)
                          Transcendence.Arith.Scl.RealTerm.zero
                          ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                  ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                                    (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                                  (B p ^ (200 : ℕ))⁻¹⁻¹).2.2.2.2.2.2.2.2.2.1
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))⁻¹).2.2.2.1
                              ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).2.2.2.1
                                (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (200 : ℕ)
                                    (Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1)))
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (B p ^ (12 : ℕ))⁻¹
                            (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                              (B p ^ (200 : ℕ))⁻¹⁻¹)
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).2.2.2.1
                              (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (12 : ℕ)
                                  (Transcendence.Arith.Scl.Rules.powEven (nat_lit 6))).1)
                            (Transcendence.Arith.Scl.Asym.realNLe
                              (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                  (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) /
                                (B p ^ (200 : ℕ))⁻¹)
                              (B p ^ (12 : ℕ))⁻¹ h))))
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))).2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (250 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                            (B p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                              (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                                    (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p38))
                                  (Transcendence.Arith.Scl.Pack.atomP _p37)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                    (nat_lit 10000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (B_ge p))))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p26)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p29)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p33))
                  (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 3) (B p ^ (12 : ℕ))⁻¹
                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹)
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (12 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p36))
                            (Transcendence.Arith.Scl.Pack.atomM _p37) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                                  (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p38))
                                (Transcendence.Arith.Scl.Pack.atomP _p37)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (B_ge p))))
                    (Transcendence.Arith.Scl.Pack.concludeLE (B p ^ (12 : ℕ))⁻¹
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹))
                      _p48
                      (Transcendence.Arith.Scl.Pack.scaleM ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹) (nat_lit 8)
                        (Transcendence.Arith.Scl.Pack.atomM _p49))
                      (nat_lit 2)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (B p ^ (12 : ℕ))⁻¹
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43)) _p48
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).2.2.2.1
                              (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (12 : ℕ)
                                  (Transcendence.Arith.Scl.Rules.powEven (nat_lit 6))).1))
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.ofLT (B p ^ (12 : ℕ))⁻¹
                              (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                  (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                (B p ^ (200 : ℕ))⁻¹⁻¹)
                              (Transcendence.Arith.Scl.Pack.atomM _p47) (Transcendence.Arith.Scl.Pack.atomP _p46)
                              (Transcendence.Arith.Scl.Asym.realNLe
                                (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                    (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) /
                                  (B p ^ (200 : ℕ))⁻¹)
                                (B p ^ (12 : ℕ))⁻¹ h))))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.ofEq
                              (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                  (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                (B p ^ (200 : ℕ))⁻¹⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.add
                                ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))))
                              (Transcendence.Arith.Scl.Pack.atomM _p46)
                              (Transcendence.Arith.Scl.Pack.addP _p50 (Transcendence.Arith.Scl.Pack.atomP _p44))
                              (Transcendence.Arith.Scl.Monomial.Proof.dist (B p ^ (200 : ℕ))⁻¹⁻¹
                                ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                  (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.RealTerm.add ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)
                                  ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                    (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                  (B p ^ (200 : ℕ))⁻¹⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.add
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))))
                                (Transcendence.Arith.Scl.Monomial.Proof.join
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ *
                                    ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                      (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                  (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                      (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                    (B p ^ (200 : ℕ))⁻¹⁻¹)
                                  (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                      (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.merge (B p ^ (200 : ℕ))⁻¹⁻¹
                                    ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                      (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                    (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                        (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                      (1 : ℝ))
                                    (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                        (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                      ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (200 : ℕ))⁻¹⁻¹)
                                    (Transcendence.Arith.Scl.Monomial.Proof.single
                                      ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                        (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                      ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                        (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                      ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)) (1 : ℝ) ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.right ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.merge
                                    ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                      (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                    (B p ^ (200 : ℕ))⁻¹⁻¹
                                    (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                        (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                      (1 : ℝ))
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                    (((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                        (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)) *
                                      ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single
                                      ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                        (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (200 : ℕ))⁻¹⁻¹)
                                    (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                      ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹ +
                                        (2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                      (1 : ℝ) ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)) ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.left ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))))))
                                (Transcendence.Arith.Scl.Monomial.Proof.add (B p ^ (200 : ℕ))⁻¹⁻¹
                                  ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)
                                  ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))))
                                (Transcendence.Arith.Scl.Rules.add_rule ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)
                                  ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))))))
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 11)
                              (Transcendence.Arith.Scl.Pack.ofEq
                                ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.RealTerm.add ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹)
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p45) (Transcendence.Arith.Scl.Pack.addP _p51 _p51)
                                (Transcendence.Arith.Scl.Monomial.Proof.dist (B p ^ (200 : ℕ))⁻¹⁻¹
                                  ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.add (B p ^ (250 : ℕ))⁻¹ (B p ^ (250 : ℕ))⁻¹)
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.RealTerm.add ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹)
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.add (B p ^ (200 : ℕ))⁻¹⁻¹ (B p ^ (250 : ℕ))⁻¹
                                    (B p ^ (250 : ℕ))⁻¹ ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹)
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹)
                                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                      ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹))
                                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                      ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (250 : ℕ))⁻¹)))
                                  (Transcendence.Arith.Scl.Rules.add_rule (B p ^ (250 : ℕ))⁻¹ (B p ^ (250 : ℕ))⁻¹))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.ofEq
                                ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                (Transcendence.Arith.Scl.Pack.atomM _p44)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p50)
                                (Transcendence.Arith.Scl.Monomial.Proof.dist (B p ^ (200 : ℕ))⁻¹⁻¹
                                  ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                    ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.scale (B p ^ (200 : ℕ))⁻¹⁻¹ (nat_lit 2)
                                    ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹)
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                      ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((2 : ℝ) * ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹))
                                    ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹) false (nat_lit 2) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ)
                                      ((B p ^ (250 : ℕ))⁻¹ + (B p ^ (250 : ℕ))⁻¹) false (nat_lit 2) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))))))
                      (Eq.refl true))))))))))
    (Eq.refl true)
))
  rw [two_mul]
  exact (abs_sub_le _ r _).trans (add_le_add hm hfrac)

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {P X Y : Plane}

/-- Approximate a momentum either in the sector of a regular bin, or very
small, by a multiple of a vector in the closed sector, controlling vertical error. -/
private theorem near_sector (hx : x.reg)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4) :
    ∃ a ∈ x.I, |X 1 - a * X 0| ≤ (p.B ^ 300)⁻¹ := by
  rcases hX with h | h
  · obtain ⟨hX, hs⟩ := hx.sector h
    refine ⟨_, hs, ?_⟩
    rw [slope, div_mul_cancel₀ _ hX.ne', sub_self, abs_zero]
    exact (
Classical.byContradiction fun (h : ¬(0 : ℝ) ≤ (B p ^ (300 : ℕ))⁻¹) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (300 : ℕ))⁻¹ (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4));
  let _p1 := Transcendence.Arith.Scl.Pack.full _p0;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.ofLT (B p ^ (300 : ℕ))⁻¹ Transcendence.Arith.Scl.RealTerm.zero
        (Transcendence.Arith.Scl.Pack.atomM _p1)
        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p0))
        (Transcendence.Arith.Scl.Asym.realNLe (0 : ℝ) (B p ^ (300 : ℕ))⁻¹ h))
      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (B p ^ (300 : ℕ))⁻¹
        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p0))
        (Transcendence.Arith.Scl.Pack.atomP _p1)
        ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).2.2.2.1
          (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (300 : ℕ)
              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)))
    (Eq.refl true)
)
  · have hlo : x.lo ∈ x.I := ⟨le_rfl, hx.lo_lt_hi.le⟩
    refine ⟨_, hlo, ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖X 1‖ + ‖x.lo * X 0‖ := norm_sub_le _ _
      _ ≤ ‖X‖ + p.U * ‖X‖ := by
        rw [norm_mul]
        gcongr
        · exact PiLp.norm_apply_le X 1
        · exact p.U_pos.le
        · exact hx.abs_le hlo
        · exact PiLp.norm_apply_le X 0
      _ ≤ _ := by exact (
Classical.byContradiction fun (h_1 : ¬‖X‖ + B p ^ (130 : ℕ) * ‖X‖ ≤ (B p ^ (300 : ℕ))⁻¹) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (130 : ℕ) * ‖X‖) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4));
  let _p1 := Transcendence.Arith.Scl.Pack.full _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (130 : ℕ) * ‖X‖) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons ‖X‖ _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (‖X‖ + B p ^ (130 : ℕ) * ‖X‖) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.full _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.tail _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.tail _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5804752));
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ) * ‖X‖)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ))) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖X‖) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ))) _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))) _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.full _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.full _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.full _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.atomP _p40;
  let _p45 := Transcendence.Arith.Scl.Pack.atomP _p25;
  let _p46 := Transcendence.Arith.Scl.Pack.atomM _p40;
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.full _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (130 : ℕ) * ‖X‖) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 32));
  let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons ‖X‖ _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (300 : ℕ))⁻¹ _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.Slots.cons (‖X‖ + B p ^ (130 : ℕ) * ‖X‖) _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.full _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.tail _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.atomP _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p56;
  let _p59 := Transcendence.Arith.Scl.Pack.tail _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 22594224));
  let _p61 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p60;
  let _p62 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p62;
  let _p64 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p63;
  let _p65 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p64;
  let _p66 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ) * ‖X‖)) _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ))) _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖X‖) _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ))) _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹) _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))) _p71;
  let _p73 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ) * ‖X‖)) _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))) _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.full _p75;
  let _p77 := Transcendence.Arith.Scl.Pack.tail _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.tail _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.tail _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.tail _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.tail _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.tail _p81;
  let _p83 := Transcendence.Arith.Scl.Pack.tail _p82;
  let _p84 := Transcendence.Arith.Scl.Pack.tail _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.tail _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.tail _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.tail _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.tail _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.atomP _p88;
  let _p90 := Transcendence.Arith.Scl.Pack.tail _p88;
  let _p91 := Transcendence.Arith.Scl.Pack.tail _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.tail _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.atomP _p81;
  let _p94 := Transcendence.Arith.Scl.Pack.atomM _p88;
  let _p95 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 73786976294838206468));
  let _p96 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (130 : ℕ)) _p95;
  let _p97 := Transcendence.Arith.Scl.Pack.full _p96;
  let _p98 := Transcendence.Arith.Scl.Pack.tail _p97;
  let _p99 := Transcendence.Arith.Scl.Pack.atomP _p98;
  let _p100 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 114724));
  let _p101 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) _p100;
  let _p102 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p101;
  let _p103 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))) _p102;
  let _p104 := Transcendence.Arith.Scl.Pack.full _p103;
  let _p105 := Transcendence.Arith.Scl.Pack.tail _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.tail _p105;
  let _p107 := Transcendence.Arith.Scl.Pack.tail _p106;
  let _p108 := Transcendence.Arith.Scl.Pack.atomP _p107;
  let _p109 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 237768));
  let _p110 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p109;
  let _p111 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))) _p110;
  let _p112 := Transcendence.Arith.Scl.Pack.full _p111;
  let _p113 := Transcendence.Arith.Scl.Pack.tail _p112;
  let _p114 := Transcendence.Arith.Scl.Pack.tail _p113;
  let _p115 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1956));
  let _p116 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p115;
  let _p117 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p116;
  let _p118 := Transcendence.Arith.Scl.Pack.full _p117;
  let _p119 := Transcendence.Arith.Scl.Pack.tail _p118;
  let _p120 := Transcendence.Arith.Scl.Pack.tail _p119;
  let _p121 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p115;
  let _p122 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p121;
  let _p123 := Transcendence.Arith.Scl.Pack.full _p122;
  let _p124 := Transcendence.Arith.Scl.Pack.tail _p123;
  let _p125 := Transcendence.Arith.Scl.Pack.tail _p124;
  let _p126 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2468));
  let _p127 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p126;
  let _p128 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p127;
  let _p129 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
      _p128;
  let _p130 := Transcendence.Arith.Scl.Pack.full _p129;
  let _p131 := Transcendence.Arith.Scl.Pack.tail _p130;
  let _p132 := Transcendence.Arith.Scl.Pack.tail _p131;
  let _p133 := Transcendence.Arith.Scl.Pack.tail _p132;
  let _p134 := Transcendence.Arith.Scl.Pack.atomM _p132;
  let _p135 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7312));
  let _p136 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
      _p135;
  let _p137 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p136;
  let _p138 := Transcendence.Arith.Scl.Pack.full _p137;
  let _p139 := Transcendence.Arith.Scl.Pack.tail _p138;
  let _p140 := Transcendence.Arith.Scl.Pack.tail _p139;
  let _p141 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5776));
  let _p142 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p141;
  let _p143 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p142;
  let _p144 := Transcendence.Arith.Scl.Pack.full _p143;
  let _p145 := Transcendence.Arith.Scl.Pack.tail _p144;
  let _p146 := Transcendence.Arith.Scl.Pack.tail _p145;
  Transcendence.Arith.Scl.splitGuard ‖X‖ Transcendence.Arith.Scl.RealTerm.zero
    (fun (h : Transcendence.Arith.Scl.RealTerm.le ‖X‖ Transcendence.Arith.Scl.RealTerm.zero) ↦
      Transcendence.Arith.Scl.Pack.finish
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (B p ^ (130 : ℕ) * ‖X‖)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p0))
            (Transcendence.Arith.Scl.Pack.atomP _p1)
            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (B p ^ (130 : ℕ) * ‖X‖)
              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
              (Transcendence.Arith.Scl.Pack.atomM _p7) (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLE ‖X‖ Transcendence.Arith.Scl.RealTerm.zero
                  (Transcendence.Arith.Scl.Pack.atomM _p6)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4)) h)
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (‖X‖ + B p ^ (130 : ℕ) * ‖X‖)
                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                    (Transcendence.Arith.Scl.Pack.atomP _p5)
                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (B p ^ (300 : ℕ))⁻¹
                      (‖X‖ + B p ^ (130 : ℕ) * ‖X‖)
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).2.2.2.1
                        (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (300 : ℕ)
                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)
                      (Transcendence.Arith.Scl.Asym.realNLe (‖X‖ + B p ^ (130 : ℕ) * ‖X‖) (B p ^ (300 : ℕ))⁻¹ h_1)))
                  (Transcendence.Arith.Scl.Pack.ofEq (‖X‖ + B p ^ (130 : ℕ) * ‖X‖)
                    (Transcendence.Arith.Scl.RealTerm.add ‖X‖ (B p ^ (130 : ℕ) * ‖X‖))
                    (Transcendence.Arith.Scl.Pack.atomM _p5)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p6)
                      (Transcendence.Arith.Scl.Pack.atomP _p7))
                    (Transcendence.Arith.Scl.Rules.add_rule ‖X‖ (B p ^ (130 : ℕ) * ‖X‖)))))
              (Eq.refl true)))
          (Transcendence.Arith.Scl.Pack.ofLE (B p ^ (130 : ℕ) * ‖X‖) Transcendence.Arith.Scl.RealTerm.zero
            (Transcendence.Arith.Scl.Pack.atomM _p1)
            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p0))
            ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (130 : ℕ)) ‖X‖).2.2.2.2.2.1
              (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (130 : ℕ)
                  (Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1
              h)))
        (Eq.refl true))
    fun (h_2 : Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero ‖X‖) ↦
    Transcendence.Arith.Scl.Pack.finish
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ) * ‖X‖))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p29)
                (Transcendence.Arith.Scl.Pack.atomP _p26)
                (Transcendence.Arith.Scl.Rules.weak_le true (B p ^ (5000 : ℕ) * ‖X‖) (B p ^ (4 : ℕ)) h
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ)) ‖X‖).2.2.2.2.1
                    (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (5000 : ℕ)
                        (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2500))).1
                    (norm_nonneg X))
                  (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                    (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p31))
                      (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.Rules.L true (B p))
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p31))
                            (Transcendence.Arith.Scl.Pack.atomP _p32)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
                              (Transcendence.Arith.Scl.Rules.L true (B p))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) Transcendence.Arith.Scl.Rules.one_rule
                                  (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                    (1 : ℝ)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                      (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                                (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑(k p) : ℝ)
                                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p) (k_ge p))
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p35))
                                    (Transcendence.Arith.Scl.Pack.atomM _p36) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p35))
                                          (Transcendence.Arith.Scl.Pack.atomP _p37)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                          (Transcendence.Arith.Scl.Pack.atomM _p37))
                                        (Transcendence.Arith.Scl.Pack.atomP _p36)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                          (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                    (Eq.refl true))))
                              (Transcendence.Arith.Scl.liftLe true (↑(k p) : ℝ) (B p) (k_le p)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                  (↑(k p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p35))
                                    (Transcendence.Arith.Scl.Pack.atomM _p36) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p35))
                                          (Transcendence.Arith.Scl.Pack.atomP _p37)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                          (Transcendence.Arith.Scl.Pack.atomM _p37))
                                        (Transcendence.Arith.Scl.Pack.atomP _p36)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                          (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p) (k_ge p)))))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                            (Transcendence.Arith.Scl.Rules.L true (B p)))
                          (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 4)
                            (Transcendence.Arith.Scl.Pack.atomM _p32))
                          (Transcendence.Arith.Scl.Pack.atomP _p33)
                          (Transcendence.Arith.Scl.Rules.npowLit true (B p) (4 : ℕ) (Eq.refl true)).2.2.1))
                      (Eq.refl true))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 498941)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p21))
                  (Transcendence.Arith.Scl.Pack.atomP _p43) Transcendence.Arith.Scl.Rules.one_rule))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 498941)
                (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p43) _p44
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Transcendence.Arith.Scl.Rules.L true (B p)))
                  (Transcendence.Arith.Scl.Pack.atomM _p26) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p45)
                  (Transcendence.Arith.Scl.Rules.npowLit true (B p) (4 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p23))
                  (Transcendence.Arith.Scl.Pack.atomP _p24)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).1)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (Transcendence.Arith.Scl.Rules.L true (B p)))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 5000)
                    (Transcendence.Arith.Scl.Pack.atomM _p25))
                  (Transcendence.Arith.Scl.Pack.atomP _p28)
                  (Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (Transcendence.Arith.Scl.Rules.L true (B p)))
                  (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 300) _p45)
                  (Transcendence.Arith.Scl.Rules.npowLit true (B p) (300 : ℕ) (Eq.refl true)).2.2.1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 37567)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p42)
                  (Transcendence.Arith.Scl.Pack.atomP _p22)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 37567)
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
                      (Transcendence.Arith.Scl.Pack.atomM _p41))
                    (Transcendence.Arith.Scl.Pack.atomM _p39))
                  (Transcendence.Arith.Scl.Pack.atomP _p42)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2)
                    (nat_lit 625) (Eq.refl true) (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 150271)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p46
                  (Transcendence.Arith.Scl.Pack.atomP _p41) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 37567)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p38))
                  (Transcendence.Arith.Scl.Pack.atomP _p39)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 586)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p46)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p38))
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 37567)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p22) _p45
                  (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                      (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                            (Transcendence.Arith.Scl.Pack.atomP _p50) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p50))
                          (Transcendence.Arith.Scl.Pack.atomP _p49)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ‖X‖))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ) * ‖X‖))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ‖X‖) (Transcendence.Arith.Scl.Pack.atomM _p28)
                    (Transcendence.Arith.Scl.Pack.atomM _p27))
                  (Transcendence.Arith.Scl.Pack.atomP _p29)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ)) ‖X‖).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ)) ‖X‖).1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                            (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                                  (Transcendence.Arith.Scl.Pack.atomP _p50) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p50))
                                (Transcendence.Arith.Scl.Pack.atomP _p49)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (B_ge p)))
                      h_2))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true ‖X‖)
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p24)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p27)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p44))
                  (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1) (B p ^ (300 : ℕ))⁻¹
                    ‖X‖
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (300 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                            (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                                  (Transcendence.Arith.Scl.Pack.atomP _p50) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p50))
                                (Transcendence.Arith.Scl.Pack.atomP _p49)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (B_ge p))))
                    (Transcendence.Arith.Scl.Pack.concludeLE (B p ^ (300 : ℕ))⁻¹
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ‖X‖) _p57
                      (Transcendence.Arith.Scl.Pack.scaleM ‖X‖ (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p58))
                      (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofLT (B p ^ (300 : ℕ))⁻¹ (‖X‖ + B p ^ (130 : ℕ) * ‖X‖)
                            (Transcendence.Arith.Scl.Pack.atomM _p56) (Transcendence.Arith.Scl.Pack.atomP _p55)
                            (Transcendence.Arith.Scl.Asym.realNLe (‖X‖ + B p ^ (130 : ℕ) * ‖X‖) (B p ^ (300 : ℕ))⁻¹
                              h_1)))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofEq (‖X‖ + B p ^ (130 : ℕ) * ‖X‖)
                              (Transcendence.Arith.Scl.RealTerm.add ‖X‖ (B p ^ (130 : ℕ) * ‖X‖))
                              (Transcendence.Arith.Scl.Pack.atomM _p55)
                              (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p58)
                                (Transcendence.Arith.Scl.Pack.atomP _p59))
                              (Transcendence.Arith.Scl.Rules.add_rule ‖X‖ (B p ^ (130 : ℕ) * ‖X‖))))
                          (Transcendence.Arith.Scl.Pack.ofLT
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (130 : ℕ) * ‖X‖))
                            (B p ^ (300 : ℕ))⁻¹
                            (Transcendence.Arith.Scl.Pack.scaleM (B p ^ (130 : ℕ) * ‖X‖) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p59))
                            _p57
                            (Transcendence.Arith.Scl.RealTerm.notLe (B p ^ (300 : ℕ))⁻¹
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (130 : ℕ) * ‖X‖))
                              (Transcendence.Arith.Scl.revLe
                                (Transcendence.Arith.Scl.RealTerm.le (B p ^ (300 : ℕ))⁻¹
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (130 : ℕ) * ‖X‖)))
                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.add
                                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ) * ‖X‖))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                                (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1)
                                  (B p ^ (300 : ℕ))⁻¹ (B p ^ (130 : ℕ) * ‖X‖)
                                  ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).2.1
                                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (300 : ℕ) (Eq.refl true)).2.1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                                          (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p48))
                                                (Transcendence.Arith.Scl.Pack.atomP _p50)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                              ((10 : ℝ) ^ (4 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p50))
                                              (Transcendence.Arith.Scl.Pack.atomP _p49)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                false (nat_lit 10000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))
                                        (B_ge p)))))
                                (Transcendence.Arith.Scl.Pack.concludeLT
                                  (Transcendence.Arith.Scl.RealTerm.add
                                    (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ) * ‖X‖))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p78)
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p89))
                                  (Transcendence.Arith.Scl.Pack.atomM _p80) (nat_lit 31)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ) * ‖X‖))
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p85)
                                              (Transcendence.Arith.Scl.Pack.atomP _p82)
                                              (Transcendence.Arith.Scl.Rules.weak_le true (B p ^ (5000 : ℕ) * ‖X‖)
                                                (B p ^ (4 : ℕ)) h
                                                ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ))
                                                              ‖X‖).2.2.2.2.1
                                                  (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (5000 : ℕ)
                                                      (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2500))).1
                                                  (norm_nonneg X))
                                                (Transcendence.Arith.Scl.RealTerm.weaken
                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                    (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p31))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                          (Transcendence.Arith.Scl.Rules.L true (B p))
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p31))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p32)
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                            (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
                                                            (Transcendence.Arith.Scl.Rules.L true (B p))
                                                            (Transcendence.Arith.Scl.chainSW
                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                              (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                Transcendence.Arith.Scl.Rules.one_rule
                                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                    (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                                                    Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                                                              (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑(k p) : ℝ)
                                                                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p)
                                                                  (k_ge p))
                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p35))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p36) (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p35))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p37)
                                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 2) (1 : ℝ))
                                                                      (2 : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 2)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p37))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p36)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (nat_lit 2)))))
                                                                  (Eq.refl true))))
                                                            (Transcendence.Arith.Scl.liftLe true (↑(k p) : ℝ) (B p)
                                                              (k_le p)
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                                (↑(k p) : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p35))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p36) (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p35))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p37)
                                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 2) (1 : ℝ))
                                                                      (2 : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 2)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p37))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p36)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (nat_lit 2)))))
                                                                  (Eq.refl true))
                                                                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p)
                                                                  (k_ge p)))))))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                          (Transcendence.Arith.Scl.Rules.L true (B p)))
                                                        (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                          (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 4)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p32))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p33)
                                                        (Transcendence.Arith.Scl.Rules.npowLit true (B p) (4 : ℕ)
                                                                (Eq.refl true)).2.2.1))
                                                    (Eq.refl true))))))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1940517)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p75))
                                              (Transcendence.Arith.Scl.Pack.atomP _p92)
                                              Transcendence.Arith.Scl.Rules.one_rule)))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1940517)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ)
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                              (Transcendence.Arith.Scl.Pack.atomM _p92) _p89
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                                (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                            (Transcendence.Arith.Scl.Pack.ofEq
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                (Transcendence.Arith.Scl.Rules.L true (B p)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p82)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p93)
                                              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (4 : ℕ)
                                                      (Eq.refl true)).2.2.1))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))))
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹)
                                              (Transcendence.Arith.Scl.Pack.negM
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ)))
                                                (Transcendence.Arith.Scl.Pack.atomP _p79))
                                              (Transcendence.Arith.Scl.Pack.atomP _p80)
                                              (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).1))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000)
                                                (Transcendence.Arith.Scl.Rules.L true (B p)))
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 5000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p81))
                                              (Transcendence.Arith.Scl.Pack.atomP _p84)
                                              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ)
                                                      (Eq.refl true)).2.2.1)))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                            (Transcendence.Arith.Scl.Pack.ofEq
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300)
                                                (Transcendence.Arith.Scl.Rules.L true (B p)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p79)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 300) _p93)
                                              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (300 : ℕ)
                                                      (Eq.refl true)).2.2.1))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                            (Transcendence.Arith.Scl.Pack.ofEq
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130)
                                                (Transcendence.Arith.Scl.Rules.L true (B p)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p77)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 130) _p93)
                                              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (130 : ℕ)
                                                      (Eq.refl true)).2.2.1)))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 146111)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                                              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p91)
                                              (Transcendence.Arith.Scl.Pack.atomP _p76)
                                              (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ))
                                                false (nat_lit 10000) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 146111)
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
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                                  (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p90))
                                                (Transcendence.Arith.Scl.Pack.atomM _p87))
                                              (Transcendence.Arith.Scl.Pack.atomP _p91)
                                              (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000)
                                                (nat_lit 4) (nat_lit 2) (nat_lit 625) (Eq.refl true) (Eq.refl true)))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 584447)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p94
                                              (Transcendence.Arith.Scl.Pack.atomP _p90)
                                              (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 146111)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p86))
                                              (Transcendence.Arith.Scl.Pack.atomP _p87)
                                              (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4)
                                                (nat_lit 5) (Eq.refl true))))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 2282)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p94)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                (Transcendence.Arith.Scl.Pack.atomP _p86))
                                              (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5)
                                                  (nat_lit 256) (nat_lit 594) (nat_lit 595) (Eq.refl true)
                                                  (Eq.refl true)).1))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 146111)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                              (Transcendence.Arith.Scl.Rules.L true (B p))
                                              (Transcendence.Arith.Scl.Pack.atomM _p76) _p93
                                              (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p48))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p48))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p50)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p50))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p49)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                        (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                          (nat_lit 10) (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                  (Eq.refl true))))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ) * ‖X‖))
                                              (Transcendence.Arith.Scl.RealTerm.add
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                                                (Transcendence.Arith.Scl.Rules.L true ‖X‖))
                                              (Transcendence.Arith.Scl.Pack.atomM _p78)
                                              (Transcendence.Arith.Scl.Pack.addP
                                                (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                (Transcendence.Arith.Scl.Pack.atomP _p83))
                                              ((Transcendence.Arith.Scl.Rules.weak_mul_rules true (B p ^ (130 : ℕ))
                                                    ‖X‖).2
                                                (Transcendence.Arith.Scl.Pack.concludeLE (1 : ℝ) (B p ^ (130 : ℕ)) _p99
                                                  (Transcendence.Arith.Scl.Pack.atomM _p97) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                        (nat_lit 18446744073709551616) (1 : ℝ))
                                                      (B p ^ (130 : ℕ))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                        (nat_lit 18446744073709551616)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p98))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p97)
                                                      (Transcendence.Arith.Scl.RealTerm.notLe (B p ^ (130 : ℕ))
                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                          (nat_lit 18446744073709551616) (1 : ℝ))
                                                        (Transcendence.Arith.Scl.revLe
                                                          (Transcendence.Arith.Scl.RealTerm.le (B p ^ (130 : ℕ))
                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                              (nat_lit 18446744073709551616) (1 : ℝ)))
                                                          (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                                                          (Transcendence.Arith.Scl.RealTerm.add
                                                            (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                                                          (Transcendence.Arith.Scl.Rules.compareLe true false false
                                                            (nat_lit 0) (nat_lit 64) (B p ^ (130 : ℕ)) (1 : ℝ)
                                                            ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (130 : ℕ)
                                                                    (Eq.refl true)).2.1
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  ((10 : ℝ) ^ (4 : ℕ))
                                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p48))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p48))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p50)
                                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 10000) (1 : ℝ))
                                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 10000)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p50))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p49)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                                                        (nat_lit 10000) (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                          (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                            (nat_lit 10))))))
                                                                  (Eq.refl true))
                                                                (B_ge p))))
                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                            (Transcendence.Arith.Scl.RealTerm.add
                                                              (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                                                            (Transcendence.Arith.Scl.Pack.addP
                                                              (Transcendence.Arith.Scl.Pack.atomP _p106)
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p105)))
                                                            (Transcendence.Arith.Scl.Pack.atomM _p104) (nat_lit 15)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                    (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p106)
                                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p103))
                                                                    (Transcendence.Arith.Scl.RealTerm.eqLe
                                                                      (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                      (Transcendence.Arith.Scl.Rules.log_one_rule
                                                                        true))))
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1023)
                                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                    (1 : ℝ) (Transcendence.Arith.Scl.Pack.atomM _p105)
                                                                    _p108
                                                                    (Transcendence.Arith.Scl.RealTerm.eqLe
                                                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                      (1 : ℝ)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                        (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                                                        Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
                                                              (Transcendence.Arith.Scl.Pack.sum
                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                    (nat_lit 27625) (1 : ℝ))
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                    (Transcendence.Arith.Scl.Rules.L true
                                                                      (B p ^ (130 : ℕ))))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 27625)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p107))
                                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p104))
                                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 27625) (1 : ℝ))
                                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                                      (Transcendence.Arith.Scl.Rules.L true
                                                                        (B p ^ (130 : ℕ))))
                                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 27625)
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p114))
                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                      (Transcendence.Arith.Scl.Rules.L true
                                                                        (B p ^ (130 : ℕ)))
                                                                      (nat_lit 16)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p112))
                                                                    (nat_lit 1)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 129)
                                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 425) (1 : ℝ))
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 32)
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              (B p)))
                                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                            (nat_lit 425)
                                                                            (Transcendence.Arith.Scl.Pack.atomM _p114))
                                                                          (Transcendence.Arith.Scl.Pack.scaleP
                                                                            (nat_lit 32)
                                                                            (Transcendence.Arith.Scl.Pack.atomP _p113))
                                                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 425) (1 : ℝ))
                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                              (nat_lit 32)
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (B p)))
                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                              (nat_lit 425)
                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                _p120))
                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (B p))
                                                                              (nat_lit 32)
                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                _p119))
                                                                            (nat_lit 0)
                                                                            (Transcendence.Arith.Scl.Pack.sum
                                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 425) (1 : ℝ))
                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                  (nat_lit 32)
                                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                                    ((10 : ℝ) ^ (4 : ℕ))))
                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                  (1 : ℝ) (nat_lit 425)
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p120))
                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                  (nat_lit 32)
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p118))
                                                                                (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 425) (1 : ℝ))
                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                    (nat_lit 32)
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      true ((10 : ℝ) ^ (4 : ℕ))))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleP
                                                                                    (nat_lit 425)
                                                                                    (Transcendence.Arith.Scl.Pack.atomP
                                                                                      _p125))
                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                      true ((10 : ℝ) ^ (4 : ℕ)))
                                                                                    (nat_lit 32)
                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                      _p123))
                                                                                  (nat_lit 0)
                                                                                  (Transcendence.Arith.Scl.Pack.sum
                                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 425) (1 : ℝ))
                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                        (nat_lit 32)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                          true (nat_lit 10000)
                                                                                          (nat_lit 1)))
                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                        (1 : ℝ) (nat_lit 425)
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p125))
                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                        (nat_lit 32)
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p124))
                                                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 425) (1 : ℝ))
                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                          (nat_lit 32)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 10000)
                                                                                            (nat_lit 1)))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                          (nat_lit 425)
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p132))
                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                            true (nat_lit 10000)
                                                                                            (nat_lit 1))
                                                                                          (nat_lit 32)
                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                            _p133))
                                                                                        (nat_lit 0)
                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                            (nat_lit 127)
                                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                                              (1 : ℝ)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                true (nat_lit 2)
                                                                                                (nat_lit 1))
                                                                                              _p134
                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                _p131)
                                                                                              (Transcendence.Arith.Scl.chainWW
                                                                                                (1 : ℝ)
                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                  true (2 : ℝ))
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 2)
                                                                                                  (nat_lit 1))
                                                                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                    true (2 : ℝ))
                                                                                                  (1 : ℝ)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                    (Transcendence.Arith.Scl.Rules.L
                                                                                                      true (2 : ℝ))
                                                                                                    (1 : ℝ) false
                                                                                                    (nat_lit 1)
                                                                                                    (nat_lit 0)
                                                                                                    Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 2)
                                                                                                    (nat_lit 1))
                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                    true (2 : ℝ))
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K2
                                                                                                    true)))))
                                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 297) (1 : ℝ))
                                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                (nat_lit 32)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 625)
                                                                                                  (nat_lit 1)))
                                                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                (1 : ℝ) (nat_lit 297)
                                                                                                _p134)
                                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                (nat_lit 32)
                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                  _p130))
                                                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 297) (1 : ℝ))
                                                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                  (nat_lit 32)
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 625)
                                                                                                    (nat_lit 1)))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                  (nat_lit 297)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                                    _p140))
                                                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 625)
                                                                                                    (nat_lit 1))
                                                                                                  (nat_lit 32)
                                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                                    _p139))
                                                                                                (nat_lit 3)
                                                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                                    (nat_lit 3)
                                                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 297)
                                                                                                        (1 : ℝ))
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 128)
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 5)
                                                                                                          (nat_lit 1)))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                        (1 : ℝ)
                                                                                                        (nat_lit 297)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                          _p140))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                        (nat_lit 128)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                                          _p138))
                                                                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 297)
                                                                                                          (1 : ℝ))
                                                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                          (nat_lit 128)
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 5)
                                                                                                            (nat_lit
                                                                                                              1)))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                          (nat_lit 297)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                                            _p146))
                                                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                          (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                            true
                                                                                                            (nat_lit 5)
                                                                                                            (nat_lit 1))
                                                                                                          (nat_lit 128)
                                                                                                          (Transcendence.Arith.Scl.Pack.atomM
                                                                                                            _p144))
                                                                                                        (nat_lit 1)
                                                                                                        (Transcendence.Arith.Scl.Pack.sum
                                                                                                          (Transcendence.Arith.Scl.Pack.mul
                                                                                                            (nat_lit
                                                                                                              593)
                                                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                              (1 : ℝ)
                                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                                true
                                                                                                                (2 : ℝ))
                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                _p146)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                _p145)
                                                                                                              (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                                                                (Transcendence.Arith.Scl.Rules.L
                                                                                                                  true
                                                                                                                  (2 :
                                                                                                                    ℝ))
                                                                                                                (1 : ℝ)
                                                                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                                                  (Transcendence.Arith.Scl.Rules.L
                                                                                                                    true
                                                                                                                    (2 :
                                                                                                                      ℝ))
                                                                                                                  (1 :
                                                                                                                    ℝ)
                                                                                                                  false
                                                                                                                  (nat_lit
                                                                                                                    1)
                                                                                                                  (nat_lit
                                                                                                                    0)
                                                                                                                  Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                594)
                                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                                true
                                                                                                                (2 :
                                                                                                                  ℝ)))
                                                                                                            (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                              (nat_lit
                                                                                                                256)
                                                                                                              (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                                true
                                                                                                                (nat_lit
                                                                                                                  5)
                                                                                                                (nat_lit
                                                                                                                  1)))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                              (Transcendence.Arith.Scl.Rules.L
                                                                                                                true
                                                                                                                (2 : ℝ))
                                                                                                              (nat_lit
                                                                                                                594)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomM
                                                                                                                _p145))
                                                                                                            (Transcendence.Arith.Scl.Pack.scaleP
                                                                                                              (nat_lit
                                                                                                                256)
                                                                                                              (Transcendence.Arith.Scl.Pack.atomP
                                                                                                                _p144))
                                                                                                            (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                                                                true
                                                                                                                (nat_lit
                                                                                                                  5)
                                                                                                                (nat_lit
                                                                                                                  256)
                                                                                                                (nat_lit
                                                                                                                  594)
                                                                                                                (nat_lit
                                                                                                                  595)
                                                                                                                (Eq.refl
                                                                                                                  true)
                                                                                                                (Eq.refl
                                                                                                                  true)).1))
                                                                                                        (Eq.refl
                                                                                                          true))))
                                                                                                  (Transcendence.Arith.Scl.Pack.mul
                                                                                                    (nat_lit 127)
                                                                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                        (nat_lit 4)
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 5)
                                                                                                          (nat_lit 1)))
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                        true
                                                                                                        (nat_lit 625)
                                                                                                        (nat_lit 1))
                                                                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                          true
                                                                                                          (nat_lit 5)
                                                                                                          (nat_lit 1))
                                                                                                        (nat_lit 4)
                                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                                          _p138))
                                                                                                      (Transcendence.Arith.Scl.Pack.atomP
                                                                                                        _p139)
                                                                                                      (Transcendence.Arith.Scl.Rules.Scale.Kpower
                                                                                                        true
                                                                                                        (nat_lit 625)
                                                                                                        (nat_lit 4)
                                                                                                        (nat_lit 5)
                                                                                                        (Eq.refl
                                                                                                          true)))))
                                                                                                (Eq.refl true)))
                                                                                            (Transcendence.Arith.Scl.Pack.mul
                                                                                              (nat_lit 31)
                                                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                                (Transcendence.Arith.Scl.RealTerm.add
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 4)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 2)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 625)
                                                                                                    (nat_lit 1)))
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                  true (nat_lit 10000)
                                                                                                  (nat_lit 1))
                                                                                                (Transcendence.Arith.Scl.Pack.addM
                                                                                                  (Transcendence.Arith.Scl.RealTerm.scale
                                                                                                    (nat_lit 4)
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 2)
                                                                                                      (nat_lit 1)))
                                                                                                  (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                    true (nat_lit 625)
                                                                                                    (nat_lit 1))
                                                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                                                    (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                                      true (nat_lit 2)
                                                                                                      (nat_lit 1))
                                                                                                    (nat_lit 4)
                                                                                                    (Transcendence.Arith.Scl.Pack.atomM
                                                                                                      _p131))
                                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                                    _p130))
                                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                                  _p133)
                                                                                                (Transcendence.Arith.Scl.Rules.Scale.Kproduct
                                                                                                  true (nat_lit 10000)
                                                                                                  (nat_lit 4)
                                                                                                  (nat_lit 2)
                                                                                                  (nat_lit 625)
                                                                                                  (Eq.refl true)
                                                                                                  (Eq.refl true))))))
                                                                                        (Eq.refl true)))
                                                                                    (Transcendence.Arith.Scl.Pack.mul
                                                                                      (nat_lit 31)
                                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.K
                                                                                          true (nat_lit 10000)
                                                                                          (nat_lit 1))
                                                                                        (Transcendence.Arith.Scl.Rules.L
                                                                                          true ((10 : ℝ) ^ (4 : ℕ)))
                                                                                        (Transcendence.Arith.Scl.Pack.atomM
                                                                                          _p124)
                                                                                        (Transcendence.Arith.Scl.Pack.atomP
                                                                                          _p123)
                                                                                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit
                                                                                          true ((10 : ℝ) ^ (4 : ℕ))
                                                                                          false (nat_lit 10000)
                                                                                          (nat_lit 1)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                            (10 : ℝ) (4 : ℕ)
                                                                                            (nat_lit 10) (nat_lit 1)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                              (nat_lit 10)))))))
                                                                                  (Eq.refl true)))
                                                                              (Transcendence.Arith.Scl.Pack.mul
                                                                                (nat_lit 31)
                                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                                    ((10 : ℝ) ^ (4 : ℕ)))
                                                                                  (Transcendence.Arith.Scl.Rules.L true
                                                                                    (B p))
                                                                                  (Transcendence.Arith.Scl.Pack.atomM
                                                                                    _p118)
                                                                                  (Transcendence.Arith.Scl.Pack.atomP
                                                                                    _p119)
                                                                                  (Transcendence.Arith.Scl.liftLe true
                                                                                    ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                                                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                                                        (Transcendence.Arith.Scl.Pack.envOf
                                                                                          _p48))
                                                                                      (Transcendence.Arith.Scl.Pack.atomM
                                                                                        _p49)
                                                                                      (nat_lit 0)
                                                                                      (Transcendence.Arith.Scl.Pack.sum
                                                                                        (Transcendence.Arith.Scl.Pack.mul
                                                                                          (nat_lit 9999)
                                                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                                                            (1 : ℝ)
                                                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                                                              (Transcendence.Arith.Scl.Pack.envOf
                                                                                                _p48))
                                                                                            (Transcendence.Arith.Scl.Pack.atomP
                                                                                              _p50)
                                                                                            Transcendence.Arith.Scl.Rules.one_rule))
                                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                                            (nat_lit 10000) (1 : ℝ))
                                                                                          ((10 : ℝ) ^ (4 : ℕ))
                                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                                            (1 : ℝ) (nat_lit 10000)
                                                                                            (Transcendence.Arith.Scl.Pack.atomM
                                                                                              _p50))
                                                                                          (Transcendence.Arith.Scl.Pack.atomP
                                                                                            _p49)
                                                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                            ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                                                            false (nat_lit 10000)
                                                                                            (nat_lit 0)
                                                                                            (Transcendence.Arith.Scl.Rules.Scale.pow
                                                                                              (10 : ℝ) (4 : ℕ)
                                                                                              (nat_lit 10) (nat_lit 1)
                                                                                              (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                                (nat_lit 10))))))
                                                                                      (Eq.refl true))))))
                                                                            (Eq.refl true))))
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                          (Transcendence.Arith.Scl.RealTerm.scale
                                                                            (nat_lit 130)
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              (B p)))
                                                                          (Transcendence.Arith.Scl.Rules.L true
                                                                            (B p ^ (130 : ℕ)))
                                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                                            (Transcendence.Arith.Scl.Rules.L true (B p))
                                                                            (nat_lit 130)
                                                                            (Transcendence.Arith.Scl.Pack.atomM _p113))
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p112)
                                                                          (Transcendence.Arith.Scl.Rules.npowLit true
                                                                                  (B p) (130 : ℕ)
                                                                                  (Eq.refl true)).2.2.1)))
                                                                    (Eq.refl true)))
                                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 26600)
                                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p103))
                                                                    _p108 Transcendence.Arith.Scl.Rules.one_rule))))
                                                            (Eq.refl true)))))
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 18446744073709551614)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p96))
                                                        _p99 Transcendence.Arith.Scl.Rules.one_rule)))
                                                  (Eq.refl true)))))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.add
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                                                (Transcendence.Arith.Scl.Rules.L true ‖X‖))
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ) * ‖X‖))
                                              (Transcendence.Arith.Scl.Pack.addM
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                                                (Transcendence.Arith.Scl.Rules.L true ‖X‖)
                                                (Transcendence.Arith.Scl.Pack.atomM _p84)
                                                (Transcendence.Arith.Scl.Pack.atomM _p83))
                                              (Transcendence.Arith.Scl.Pack.atomP _p85)
                                              ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ))
                                                                        ‖X‖).2.2.2.2.2.2.2.2.2.2.1
                                                ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ)) ‖X‖).1
                                                  ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ)
                                                          (Eq.refl true)).2.1
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                        Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                          (Transcendence.Arith.Scl.Pack.envOf _p48))
                                                        (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                              Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                (Transcendence.Arith.Scl.Pack.envOf _p48))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p50)
                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000)
                                                              (1 : ℝ))
                                                            ((10 : ℝ) ^ (4 : ℕ))
                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                              (Transcendence.Arith.Scl.Pack.atomM _p50))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p49)
                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                              ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                              (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                                (nat_lit 10) (nat_lit 1)
                                                                (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                  (nat_lit 10))))))
                                                        (Eq.refl true))
                                                      (B_ge p)))
                                                  h_2))))))))
                                  (Eq.refl true)))))))
                      (Eq.refl true)))))))))
      (Eq.refl true)
)

/-- The first factor's horizontal momentum is pinned near one nth of
the total. See (t:pin). -/
private theorem Retain.near_horizontal (h : x.Retain y w n)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / n| ≤ (p.B ^ 8)⁻¹ := by
  obtain ⟨a, ha, haX⟩ := near_sector h.regX hX
  obtain ⟨b, hb, hbY⟩ := near_sector h.regY hY
  have hg := gap h.1 h.2.1 ha hb
  have hab := lt_of_lt_of_le p.g_pos hg
  -- Solve for X's contribution. First term: exact weighted average
  -- formula using the bin slopes. Second: vertical errors divided by gap.
  have eqn :
      X 0 - P 0 / n =
      ((b - slope P) / (b - a) - 1 / n) * P 0 +
      ((X 1 - a * X 0) + (Y 1 - b * Y 0)) / (b - a) := by
    rw [sub_mul, one_div_mul_eq_div, div_mul_eq_mul_div, sub_mul,
      slope, div_mul_cancel₀ _ hP.ne', sub_add_eq_add_sub, ← add_div]
    congr 1
    rw [eq_div_iff hab.ne', ← e]
    simp only [PiLp.add_apply]
    ring
  rw [eqn]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos hab, abs_of_pos hP]
  calc
    _ ≤ (2 * p.chi) * p.B ^ 2 + ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) / p.g := by
      exact add_le_add
        (mul_le_mul (h.stable ha hb hs) hB hP.le (mul_nonneg (by norm_num) p.chi_pos.le))
        (div_le_div₀ (by exact (
Classical.byContradiction fun (h : ¬(0 : ℝ) ≤ (B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (300 : ℕ))⁻¹ _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.full _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.tail _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.atomM _p2;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (B p ^ (300 : ℕ))⁻¹
          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p1))
          (Transcendence.Arith.Scl.Pack.atomP _p2)
          ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).2.2.2.1
            (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (300 : ℕ)
                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1))
        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (B p ^ (300 : ℕ))⁻¹
          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p1))
          (Transcendence.Arith.Scl.Pack.atomP _p2)
          ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).2.2.2.1
            (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (300 : ℕ)
                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLT ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹)
          Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p3)
          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
          (Transcendence.Arith.Scl.Asym.realNLe (0 : ℝ) ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) h))
        (Transcendence.Arith.Scl.Pack.ofEqRev
          (Transcendence.Arith.Scl.RealTerm.add (B p ^ (300 : ℕ))⁻¹ (B p ^ (300 : ℕ))⁻¹)
          ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹)
          (Transcendence.Arith.Scl.Pack.addM (B p ^ (300 : ℕ))⁻¹ (B p ^ (300 : ℕ))⁻¹ _p4 _p4)
          (Transcendence.Arith.Scl.Pack.atomP _p3)
          (Transcendence.Arith.Scl.Rules.add_rule (B p ^ (300 : ℕ))⁻¹ (B p ^ (300 : ℕ))⁻¹))))
    (Eq.refl true)
))
          ((abs_add_le _ _).trans (add_le_add haX hbY)) p.g_pos hg)
    _ ≤ _ := by exact (
Classical.byContradiction
  fun
    (h :
      ¬(2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ) +
            ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) / (B p ^ (200 : ℕ))⁻¹ ≤
          (B p ^ (8 : ℕ))⁻¹) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 11664));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹))
      _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))⁻¹) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.full _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.tail _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.tail _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.atomM _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.atomP _p25;
  let _p30 := Transcendence.Arith.Scl.Pack.atomP _p20;
  let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p32 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.full _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 64));
  let _p36 := Transcendence.Arith.Scl.Pack.Slots.cons ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹) _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (8 : ℕ))⁻¹ _p36;
  let _p38 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ) + ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) / (B p ^ (200 : ℕ))⁻¹)
      _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.Slots.cons ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ)) _p38;
  let _p40 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * (B p ^ (200 : ℕ))⁻¹⁻¹) _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.full _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.atomP _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.atomP _p46;
  let _p49 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 240752));
  let _p50 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹) _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹) _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))) _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))) _p53;
  let _p55 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)) _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))⁻¹) _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))) _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p58;
  let _p60 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p59;
  let _p61 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p60;
  let _p62 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹⁻¹) _p62;
  let _p64 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.full _p64;
  let _p66 := Transcendence.Arith.Scl.Pack.tail _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.tail _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.tail _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.tail _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.tail _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.tail _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.tail _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.tail _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.tail _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.tail _p75;
  let _p77 := Transcendence.Arith.Scl.Pack.tail _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.tail _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.atomP _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.atomM _p78;
  let _p81 := Transcendence.Arith.Scl.Pack.tail _p78;
  let _p82 := Transcendence.Arith.Scl.Pack.tail _p81;
  let _p83 := Transcendence.Arith.Scl.Pack.atomP _p70;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.ofLE
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
            (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p26)
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p16))
            (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                (Eq.refl true) (Eq.refl true)).1)
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 785)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p13))
                (Transcendence.Arith.Scl.Pack.atomP _p28) Transcendence.Arith.Scl.Rules.one_rule))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 785)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p28) _p29
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p21))
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (8 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8) _p30)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (8 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p17) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p30)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p15) (Transcendence.Arith.Scl.Pack.atomM _p27)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p26
                (Transcendence.Arith.Scl.Pack.atomP _p14) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 12)
                  (Transcendence.Arith.Scl.Pack.atomM _p20))
                (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (12 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p19)
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p14))
                  (Transcendence.Arith.Scl.Pack.atomM _p18))
                (Transcendence.Arith.Scl.Pack.atomP _p19)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p16))
                (Transcendence.Arith.Scl.Pack.atomP _p18)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p22) _p30
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                    (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32))
                          (Transcendence.Arith.Scl.Pack.atomP _p34) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p34))
                        (Transcendence.Arith.Scl.Pack.atomP _p33)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹))
                (Transcendence.Arith.Scl.Pack.atomM _p24)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p17)
                  (Transcendence.Arith.Scl.Pack.atomP _p15))
                ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (2 : ℕ)) (B p ^ (12 : ℕ))⁻¹).2.2.2.2.2.2.2.2.2.2.1
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (2 : ℕ)) (B p ^ (12 : ℕ))⁻¹).1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                          (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32))
                                (Transcendence.Arith.Scl.Pack.atomP _p34) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p34))
                              (Transcendence.Arith.Scl.Pack.atomP _p33)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (B_ge p)))
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (12 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                            (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32))
                                  (Transcendence.Arith.Scl.Pack.atomP _p34) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p34))
                                (Transcendence.Arith.Scl.Pack.atomP _p33)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (B_ge p))))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                (Transcendence.Arith.Scl.Pack.atomM _p23)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p24)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p29))
                (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 2) (B p ^ (8 : ℕ))⁻¹
                  (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹)
                  ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (8 : ℕ))).2.1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (8 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                          (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32))
                                (Transcendence.Arith.Scl.Pack.atomP _p34) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p34))
                              (Transcendence.Arith.Scl.Pack.atomP _p33)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (B_ge p))))
                  (Transcendence.Arith.Scl.Pack.concludeLE (B p ^ (8 : ℕ))⁻¹
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹)) _p45
                    (Transcendence.Arith.Scl.Pack.scaleM (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹) (nat_lit 4)
                      (Transcendence.Arith.Scl.Pack.atomM _p47))
                    (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofLT (B p ^ (8 : ℕ))⁻¹
                            ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ) +
                              ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) / (B p ^ (200 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.Pack.atomM _p44) (Transcendence.Arith.Scl.Pack.atomP _p43)
                            (Transcendence.Arith.Scl.Asym.realNLe
                              ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ) +
                                ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) / (B p ^ (200 : ℕ))⁻¹)
                              (B p ^ (8 : ℕ))⁻¹ h)))
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofEq
                            ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ) +
                              ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) / (B p ^ (200 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.add ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ))
                              (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * (B p ^ (200 : ℕ))⁻¹⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p43)
                            (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p42)
                              (Transcendence.Arith.Scl.Pack.atomP _p41))
                            (Transcendence.Arith.Scl.Rules.add_rule ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ))
                              (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) / (B p ^ (200 : ℕ))⁻¹)))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofEq ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p42)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p47))
                            (Transcendence.Arith.Scl.Monomial.Proof.dist (B p ^ (2 : ℕ)) ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (12 : ℕ))⁻¹)
                              ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Monomial.Proof.join
                                (B p ^ (2 : ℕ) * ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹))
                                ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * B p ^ (2 : ℕ))
                                ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * (B p ^ (2 : ℕ) * (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge (B p ^ (2 : ℕ))
                                  ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹) (B p ^ (2 : ℕ) * (1 : ℝ))
                                  ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * (1 : ℝ))
                                  ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * (B p ^ (2 : ℕ) * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeR ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                                    (B p ^ (2 : ℕ) * (1 : ℝ)) (1 : ℝ) (B p ^ (2 : ℕ) * (1 : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.right (B p ^ (2 : ℕ) * (1 : ℝ)))))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                                  (B p ^ (2 : ℕ)) ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * (1 : ℝ)) (B p ^ (2 : ℕ) * (1 : ℝ))
                                  ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹ * (B p ^ (2 : ℕ) * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (2 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeL ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹) (1 : ℝ)
                                    (B p ^ (2 : ℕ) * (1 : ℝ)) (B p ^ (2 : ℕ) * (1 : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.left (B p ^ (2 : ℕ) * (1 : ℝ))))))
                              (Transcendence.Arith.Scl.Monomial.Proof.scale (B p ^ (2 : ℕ)) (nat_lit 2)
                                (B p ^ (12 : ℕ))⁻¹ (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.Monomial.Proof.rfl' (B p ^ (2 : ℕ) * (B p ^ (12 : ℕ))⁻¹)))
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                                (B p ^ (12 : ℕ))⁻¹ false (nat_lit 2) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (12 : ℕ))⁻¹ false (nat_lit 2)
                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofEq
                              (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * (B p ^ (200 : ℕ))⁻¹⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.add ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)
                                ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.addP _p48 _p48)
                              (Transcendence.Arith.Scl.Monomial.Proof.dist (B p ^ (200 : ℕ))⁻¹⁻¹
                                ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.add (B p ^ (300 : ℕ))⁻¹ (B p ^ (300 : ℕ))⁻¹)
                                (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * (B p ^ (200 : ℕ))⁻¹⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.add ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹))
                                (Transcendence.Arith.Scl.Monomial.Proof.join
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹))
                                  (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * (B p ^ (200 : ℕ))⁻¹⁻¹)
                                  (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.merge (B p ^ (200 : ℕ))⁻¹⁻¹
                                    ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                    (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * (1 : ℝ))
                                    (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (200 : ℕ))⁻¹⁻¹)
                                    (Transcendence.Arith.Scl.Monomial.Proof.single
                                      ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹))
                                    (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                      ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                      (1 : ℝ) ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.right ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.merge
                                    ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) (B p ^ (200 : ℕ))⁻¹⁻¹
                                    (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * (1 : ℝ))
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                    (((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) * ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single
                                      ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single (B p ^ (200 : ℕ))⁻¹⁻¹)
                                    (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                      ((B p ^ (300 : ℕ))⁻¹ + (B p ^ (300 : ℕ))⁻¹) (1 : ℝ)
                                      ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ)) ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.left ((B p ^ (200 : ℕ))⁻¹⁻¹ * (1 : ℝ))))))
                                (Transcendence.Arith.Scl.Monomial.Proof.add (B p ^ (200 : ℕ))⁻¹⁻¹ (B p ^ (300 : ℕ))⁻¹
                                  (B p ^ (300 : ℕ))⁻¹ ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)
                                  ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)))
                                (Transcendence.Arith.Scl.Rules.add_rule (B p ^ (300 : ℕ))⁻¹ (B p ^ (300 : ℕ))⁻¹))))
                          (Transcendence.Arith.Scl.Pack.ofLT
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                              ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹))
                            (B p ^ (8 : ℕ))⁻¹
                            (Transcendence.Arith.Scl.Pack.scaleM ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)
                              (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p46))
                            _p45
                            (Transcendence.Arith.Scl.RealTerm.notLe (B p ^ (8 : ℕ))⁻¹
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.revLe
                                (Transcendence.Arith.Scl.RealTerm.le (B p ^ (8 : ℕ))⁻¹
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                    ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)))
                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.add
                                  (Transcendence.Arith.Scl.Rules.L true ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                                (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 2)
                                  (B p ^ (8 : ℕ))⁻¹ ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹)
                                  ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (8 : ℕ))).2.1
                                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (8 : ℕ) (Eq.refl true)).2.1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                                          (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                (Transcendence.Arith.Scl.Pack.atomP _p34)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                              ((10 : ℝ) ^ (4 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p34))
                                              (Transcendence.Arith.Scl.Pack.atomP _p33)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                false (nat_lit 10000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))
                                        (B_ge p)))))
                                (Transcendence.Arith.Scl.Pack.concludeLT
                                  (Transcendence.Arith.Scl.RealTerm.add
                                    (Transcendence.Arith.Scl.Rules.L true ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p74)
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p79))
                                  (Transcendence.Arith.Scl.Pack.atomM _p73) (nat_lit 15)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 22)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p80)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                (Transcendence.Arith.Scl.Pack.atomP _p67))
                                              (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5)
                                                  (nat_lit 256) (nat_lit 594) (nat_lit 595) (Eq.refl true)
                                                  (Eq.refl true)).1))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 19517)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p64))
                                              (Transcendence.Arith.Scl.Pack.atomP _p82)
                                              Transcendence.Arith.Scl.Rules.one_rule)))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 19517)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ)
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                              (Transcendence.Arith.Scl.Pack.atomM _p82) _p79
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                                (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))))
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ))⁻¹)
                                              (Transcendence.Arith.Scl.Pack.negM
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ)))
                                                (Transcendence.Arith.Scl.Pack.atomP _p71))
                                              (Transcendence.Arith.Scl.Pack.atomP _p73)
                                              (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (8 : ℕ))).1))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEq
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (8 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                                (Transcendence.Arith.Scl.Rules.L true (B p)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p71)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8) _p83)
                                              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (8 : ℕ)
                                                      (Eq.refl true)).2.2.1))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEq
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹⁻¹)
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹))
                                              (Transcendence.Arith.Scl.Pack.atomM _p66)
                                              (Transcendence.Arith.Scl.Pack.atomM _p81)
                                              (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))⁻¹).1)))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 5887)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p80
                                              (Transcendence.Arith.Scl.Pack.atomP _p65)
                                              (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEq
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹)
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))))
                                              (Transcendence.Arith.Scl.Pack.atomM _p77)
                                              (Transcendence.Arith.Scl.Pack.atomM _p76)
                                              (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).1)))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))))
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
                                              (Transcendence.Arith.Scl.Pack.negM
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                                                (Transcendence.Arith.Scl.Pack.atomP _p75))
                                              (Transcendence.Arith.Scl.Pack.atomP _p81)
                                              (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).1))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300)
                                                (Transcendence.Arith.Scl.Rules.L true (B p)))
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ)))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 300)
                                                (Transcendence.Arith.Scl.Pack.atomM _p70))
                                              (Transcendence.Arith.Scl.Pack.atomP _p76)
                                              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (300 : ℕ)
                                                      (Eq.refl true)).2.2.1)))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEq
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200)
                                                (Transcendence.Arith.Scl.Rules.L true (B p)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p75)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 200) _p83)
                                              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ)
                                                      (Eq.refl true)).2.2.1))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1471)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                                              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p69)
                                              (Transcendence.Arith.Scl.Pack.atomP _p72)
                                              (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ))
                                                false (nat_lit 10000) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                  (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1471)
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
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                                  (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                (Transcendence.Arith.Scl.Pack.atomM _p68))
                                              (Transcendence.Arith.Scl.Pack.atomP _p69)
                                              (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000)
                                                (nat_lit 4) (nat_lit 2) (nat_lit 625) (Eq.refl true) (Eq.refl true))))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1471)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p67))
                                              (Transcendence.Arith.Scl.Pack.atomP _p68)
                                              (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4)
                                                (nat_lit 5) (Eq.refl true)))))
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1471)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                              (Transcendence.Arith.Scl.Rules.L true (B p))
                                              (Transcendence.Arith.Scl.Pack.atomM _p72) _p83
                                              (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p34)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                      ((10 : ℝ) ^ (4 : ℕ))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p34))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p33)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                        (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                          (nat_lit 10) (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                  (Eq.refl true)))))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEq
                                              (Transcendence.Arith.Scl.Rules.L true
                                                ((B p ^ (200 : ℕ))⁻¹⁻¹ * (B p ^ (300 : ℕ))⁻¹))
                                              (Transcendence.Arith.Scl.RealTerm.add
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹⁻¹)
                                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (300 : ℕ))⁻¹))
                                              (Transcendence.Arith.Scl.Pack.atomM _p74)
                                              (Transcendence.Arith.Scl.Pack.addP
                                                (Transcendence.Arith.Scl.Pack.atomP _p66)
                                                (Transcendence.Arith.Scl.Pack.atomP _p77))
                                              ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (200 : ℕ))⁻¹⁻¹
                                                                        (B p ^ (300 : ℕ))⁻¹).2.2.2.2.2.2.2.2.2.2.1
                                                ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (200 : ℕ))⁻¹⁻¹
                                                      (B p ^ (300 : ℕ))⁻¹).1
                                                  ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                          (B p ^ (200 : ℕ))⁻¹).2.1
                                                    ((Transcendence.Arith.Scl.Rules.inv_rules true
                                                            (B p ^ (200 : ℕ))).2.1
                                                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ)
                                                              (Eq.refl true)).2.1
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                          (B p)
                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                            Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                            (Transcendence.Arith.Scl.Pack.zeroP
                                                              (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                            (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p34)
                                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000)
                                                                  (1 : ℝ))
                                                                ((10 : ℝ) ^ (4 : ℕ))
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                  (nat_lit 10000)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p34))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p33)
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                  ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                  (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                    (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                      (nat_lit 10))))))
                                                            (Eq.refl true))
                                                          (B_ge p)))))
                                                  ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (300 : ℕ))).2.1
                                                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (300 : ℕ)
                                                            (Eq.refl true)).2.1
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                          Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                          (Transcendence.Arith.Scl.Pack.zeroP
                                                            (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                          (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                                Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p34)
                                                                Transcendence.Arith.Scl.Rules.one_rule))
                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000)
                                                                (1 : ℝ))
                                                              ((10 : ℝ) ^ (4 : ℕ))
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                (nat_lit 10000)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p34))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p33)
                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                                                                (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ)
                                                                  (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                    (nat_lit 10))))))
                                                          (Eq.refl true))
                                                        (B_ge p))))))))))))
                                  (Eq.refl true))))))))
                    (Eq.refl true)))))))))
    (Eq.refl true)
)

theorem Retain.pin_of_near {d : ℕ} (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ := by
  have hx := h.near_horizontal hX hY e hP hB hs
  refine ⟨hx, ?_⟩
  have hsum : X 0 + Y 0 = P 0 := congrArg (fun Q : Plane => Q 0) e
  have eqn : Y 0 / d - P 0 / (d + 1 : ℕ) = -(X 0 - P 0 / (d + 1 : ℕ)) / d := by
    rw [← hsum]
    push_cast
    field_simp
    ring
  rw [eqn, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (d : ℝ))]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  exact (div_le_self (abs_nonneg _) hd1).trans hx

/-- Conversely, for a momentum sum in the prescribed bins, a horizontal
fraction within the tolerance suffices for retention. The momentum slopes
themselves are witnesses. -/
theorem retain (hx : x.AcceptX) (hy : y.AcceptY) (hw : w.reg)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I) (hs : slope P ∈ w.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    x.Retain y w n := by
  have hP : 0 < P 0 := e ▸ (show 0 < (X + Y) 0 from add_pos hX hY)
  have hg := lt_of_lt_of_le p.g_pos (gap hx hy hX' hY')
  have efrac : (slope Y - slope P) / (slope Y - slope X) = X 0 / P 0 := by
    rw [div_eq_div_iff hg.ne' hP.ne', ← e]
    simp only [slope, PiLp.add_apply]
    field_simp
    ring
  exact ⟨hx, hy, hw, _, hX', _, hY', _, hs, by rwa [efrac]⟩

theorem exists_retain (hx : x.AcceptX) (hy : y.AcceptY)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    ∃ w : p.Bin, x.Retain y w n ∧ slope P ∈ w.I := by
  have hs : |slope P| ≤ p.U := by
    have hx := hx.1.abs_le hX'
    have hy := hy.1.abs_le hY'
    rw [slope, abs_div, abs_of_pos hX, div_le_iff₀ hX] at hx
    rw [slope, abs_div, abs_of_pos hY, div_le_iff₀ hY] at hy
    rw [← e, slope, abs_div, PiLp.add_apply, PiLp.add_apply, abs_of_pos (add_pos hX hY),
      div_le_iff₀ (add_pos hX hY), mul_add]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  obtain ⟨w, hw, hs⟩ := p.exists_reg_bin hs
  exact ⟨w, retain hx hy hw hX hY e hX' hY' hs hfrac, hs⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
