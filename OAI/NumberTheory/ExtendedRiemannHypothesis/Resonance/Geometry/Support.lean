module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Support estimates for the pulse cells

The common and input walls, the especially large support needed for
controllers, and gap-wall bounds separating packets at small support.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable {q : ℕ} (p : Params q) (P : Plane)

private theorem coords {K : Cell} (x y : ℝ) (h : !₂[x, y] ∈ K) :
    P 0 * x + P 1 * y ≤ K.support P := by
  simpa [plane_inner, mul_comm] using K.inner_le_support h P

theorem Kcom_horizontal :
    -p.W * P 0 ≤ p.Kcom.support P := by
  rw [mul_comm]
  simpa using (coords P (K := p.Kcom) (-p.W) 0 (Cell.mem_hull (by simp [common])))

theorem Kcom_lower :
    p.W * (-p.T * P 0 - P 1) ≤ p.Kcom.support P := by
  rw [show p.W * (-p.T * P 0 - P 1) =
    P 0 * (-p.W * p.T) + P 1 * (-p.W) by ring]
  exact coords P _ _ (Cell.mem_hull (by simp [common, lowerSite]))

theorem Kin_diagonal :
    p.W * (P 0 + P 1) ≤ p.Kin.support P := by
  rw [mul_comm, add_mul]
  exact coords P _ _ (Cell.mem_hull (by simp [Kinsites, K0sites]))

theorem S_lower :
    p.B ^ 6000 * (|P 0| + max (-P 1) 0) ≤ p.S.support P := by
  change p.extent * _ ≤ _
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  rw [mul_comm, add_mul, abs_eq_max_neg, max_mul_of_nonneg _ _ he, max_mul_of_nonneg _ _ he,
    neg_mul, ← mul_neg, neg_mul, ← mul_neg, show 0 * p.extent = P 1 * 0 by simp]
  simp only [max_def]; split_ifs
  all_goals exact coords P _ _ (Cell.mem_hull (by simp [Ssites]))

theorem S_horizontal :
    p.B ^ 6000 * |P 0| ≤ p.S.support P :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _))
    (pow_nonneg p.B_pos.le _)) (p.S_lower P)

/-! ### Gap separation -/

private theorem gap_scale : p.g * p.B ^ 210 = p.B ^ 10 := by
  rw [show 210 = 200 + 10 by rfl, pow_add, ← mul_assoc, g,
    inv_mul_cancel₀ (pow_ne_zero _ p.B_pos.ne'), one_mul]

variable {P}

theorem Kup_lower (h : 0 < P 0) (hs : slope P ≤ 2 * p.g) :
    p.B ^ 10 * P 0 ≤ p.Kup.support P := by
  have hm : p.upTip ∈ p.Kup := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]

theorem Kdown_lower (h : 0 < P 0) (hs : -(2 * p.g) ≤ slope P) :
    p.B ^ 10 * P 0 ≤ p.Kdown.support P := by
  have hm : p.downTip ∈ p.Kdown := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]

private theorem gap_cost (h : p.eta ≤ P 0) : p.B ^ 4 < p.B ^ 10 * P 0 := by
  exact (
Classical.byContradiction fun (h_1 : ¬B p ^ (4 : ℕ) < B p ^ (10 : ℕ) * WithLp.ofLp P (0 : Fin (2 : ℕ))) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 10640));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))⁻¹) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (B p ^ (10 : ℕ) * WithLp.ofLp P (0 : Fin (2 : ℕ)))) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (10 : ℕ))) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
      _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ))) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p12;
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
  let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.full _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.atomP _p19;
  let _p33 := Transcendence.Arith.Scl.Pack.atomM _p30;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
            (Transcendence.Arith.Scl.Pack.ofLE
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (10 : ℕ) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p23)
              (Transcendence.Arith.Scl.Pack.atomP _p20)
              (Transcendence.Arith.Scl.liftLe true (B p ^ (10 : ℕ) * WithLp.ofLp P (0 : Fin (2 : ℕ))) (B p ^ (4 : ℕ))
                (Transcendence.Arith.Scl.Asym.realNLt (B p ^ (4 : ℕ)) (B p ^ (10 : ℕ) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                  h_1)
                ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (10 : ℕ)) (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                  ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (10 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p25))
                        (Transcendence.Arith.Scl.Pack.atomM _p26) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p25))
                              (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                              (Transcendence.Arith.Scl.Pack.atomM _p27))
                            (Transcendence.Arith.Scl.Pack.atomP _p26)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                              (nat_lit 10000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                        (Eq.refl true))
                      (B_ge p)))
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (B p ^ (2 : ℕ))⁻¹
                    (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p25))
                            (Transcendence.Arith.Scl.Pack.atomM _p26) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p25))
                                  (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p27))
                                (Transcendence.Arith.Scl.Pack.atomP _p26)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (B_ge p))))
                    h)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 849)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p13))
                (Transcendence.Arith.Scl.Pack.atomP _p31) Transcendence.Arith.Scl.Rules.one_rule))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 849)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p31) (Transcendence.Arith.Scl.Pack.atomP _p30)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p28))
                (Transcendence.Arith.Scl.Pack.atomP _p29)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p20) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p32)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (4 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p28) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p32)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (10 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 10)
                  (Transcendence.Arith.Scl.Pack.atomM _p19))
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (10 : ℕ) (Eq.refl true)).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p17)
                (Transcendence.Arith.Scl.Pack.atomP _p18)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p16))
                  (Transcendence.Arith.Scl.Pack.atomM _p15))
                (Transcendence.Arith.Scl.Pack.atomP _p17)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p33
                (Transcendence.Arith.Scl.Pack.atomP _p16) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p14))
                (Transcendence.Arith.Scl.Pack.atomP _p15)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                  (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.ofLE
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p33)
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p14))
              (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                  (Eq.refl true) (Eq.refl true)).1)
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p18) _p32
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p25))
                    (Transcendence.Arith.Scl.Pack.atomM _p26) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p25))
                          (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p27))
                        (Transcendence.Arith.Scl.Pack.atomP _p26)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.atomP _p21)
                (Transcendence.Arith.Scl.liftLe true (B p ^ (2 : ℕ))⁻¹ (WithLp.ofLp P (0 : Fin (2 : ℕ))) h
                  ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).2.1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p25))
                          (Transcendence.Arith.Scl.Pack.atomM _p26) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p25))
                                (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p27))
                              (Transcendence.Arith.Scl.Pack.atomP _p26)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (B_ge p)))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (B p ^ (10 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (10 : ℕ) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (B p ^ (10 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p22) (Transcendence.Arith.Scl.Pack.atomM _p21))
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (10 : ℕ))
                                          (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2.2.2.2.2.2.2.2.1
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (10 : ℕ)) (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (10 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p25))
                          (Transcendence.Arith.Scl.Pack.atomM _p26) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p25))
                                (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p27))
                              (Transcendence.Arith.Scl.Pack.atomP _p26)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (B_ge p)))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (B p ^ (2 : ℕ))⁻¹
                      (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                            (B p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p25))
                              (Transcendence.Arith.Scl.Pack.atomM _p26) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p25))
                                    (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p27))
                                  (Transcendence.Arith.Scl.Pack.atomP _p26)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                    (nat_lit 10000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (B_ge p))))
                      h)))))))))
    (Eq.refl true)
)

theorem Kup_slope (h : p.eta ≤ P 0) (hU : p.Kup.support P ≤ p.B ^ 4) :
    2 * p.g < slope P := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kup_lower (p.eta_pos.trans_le h) hs).trans hU)

theorem Kdown_slope (h : p.eta ≤ P 0) (hD : p.Kdown.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kdown_lower (p.eta_pos.trans_le h) hs).trans hD)

theorem Kin_slope (h : p.eta ≤ P 0) (hI : p.Kin.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  have hp := p.eta_pos.trans_le h
  have hl : P 0 / 2 ≤ P 0 + P 1 := by
    have hsmall : 2 * p.g ≤ 1 / 2 := by exact (
Classical.byContradiction fun (h : ¬(2 : ℝ) * (B p ^ (200 : ℕ))⁻¹ ≤ (1 / 2 : ℝ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 808));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.full _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.tail _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1604));
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.full _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.tail _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.full _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.tail _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.atomP _p5;
  let _p17 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹)) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹) _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.full _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.atomP _p24;
  let _p26 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2)) _p12;
  let _p27 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.full _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) * (2 : ℝ)⁻¹) _p12;
  let _p32 := Transcendence.Arith.Scl.Pack.full _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (200 : ℕ))⁻¹ _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.full _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (1 : ℝ))
          (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 200) (Transcendence.Arith.Scl.Pack.atomM _p5))
          (Transcendence.Arith.Scl.Pack.atomP _p3)
          (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (1 : ℝ))
            (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 200) (Transcendence.Arith.Scl.Pack.atomP _p11))
            (Transcendence.Arith.Scl.Pack.atomM _p10) (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 199)
                (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (B p))
                  (Transcendence.Arith.Scl.Pack.atomM _p11) (Transcendence.Arith.Scl.Pack.atomP _p9)
                  (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (B p))
                    (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (1 : ℝ) false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
                      (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑(k p) : ℝ)
                        (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p) (k_ge p))
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p13))
                          (Transcendence.Arith.Scl.Pack.atomM _p14) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p13))
                                (Transcendence.Arith.Scl.Pack.atomP _p15) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomM _p15))
                              (Transcendence.Arith.Scl.Pack.atomP _p14)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                          (Eq.refl true))))
                    (Transcendence.Arith.Scl.liftLe true (↑(k p) : ℝ) (B p) (k_le p)
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑(k p) : ℝ)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p13))
                          (Transcendence.Arith.Scl.Pack.atomM _p14) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p13))
                                (Transcendence.Arith.Scl.Pack.atomP _p15) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomM _p15))
                              (Transcendence.Arith.Scl.Pack.atomP _p14)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p) (k_ge p)))))))
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 200)
                  (Transcendence.Arith.Scl.Pack.atomM _p9))
                (Transcendence.Arith.Scl.Pack.atomP _p10)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.2.1))
            (Eq.refl true)))
        (Transcendence.Arith.Scl.Pack.ofLT
          (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)))
          (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
          (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p16))
          (Transcendence.Arith.Scl.Pack.atomP _p4)
          (Transcendence.Arith.Scl.Pack.concludeLT
            (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)))
            (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p24))
            (Transcendence.Arith.Scl.Pack.atomM _p21) (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                (1 : ℝ) (Transcendence.Arith.Scl.Pack.atomM _p22) _p25
                (Transcendence.Arith.Scl.chainWW (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                  (Transcendence.Arith.Scl.RealTerm.eqLe
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (Transcendence.Arith.Scl.Rules.Scale.K2 true))
                  (Transcendence.Arith.Scl.RealTerm.eqLe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                      false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.neg (1 : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.negM (1 : ℝ) _p25) (Transcendence.Arith.Scl.Pack.atomP _p23)
                  (Transcendence.Arith.Scl.chainWS (Transcendence.Arith.Scl.RealTerm.neg (1 : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (2 : ℝ)⁻¹))
                    (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹))
                    (Transcendence.Arith.Scl.chainWW (Transcendence.Arith.Scl.RealTerm.neg (1 : ℝ))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2))
                      (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (2 : ℝ)⁻¹))
                      (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.RealTerm.neg (1 : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2))
                        (Transcendence.Arith.Scl.Pack.atomM _p30) (Transcendence.Arith.Scl.Pack.atomM _p29) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.atomM _p28) (Transcendence.Arith.Scl.Pack.atomP _p30)
                            (Transcendence.Arith.Scl.chainWW
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                              (Transcendence.Arith.Scl.RealTerm.eqLe
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                (Transcendence.Arith.Scl.Rules.Scale.K2 true))
                              (Transcendence.Arith.Scl.RealTerm.eqLe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                (1 : ℝ)
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                  Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.neg
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2))
                            (Transcendence.Arith.Scl.Pack.negM
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                              (Transcendence.Arith.Scl.Pack.atomP _p28))
                            (Transcendence.Arith.Scl.Pack.atomP _p29)
                            (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 2))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.RealTerm.eqGe
                        (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (2 : ℝ)⁻¹))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2))
                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((1 : ℝ) * (2 : ℝ)⁻¹) false (nat_lit 1)
                          (nat_lit 2)
                          (Transcendence.Arith.Scl.Rules.Scale.mul (1 : ℝ) (2 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 1) false
                            (nat_lit 1) (nat_lit 2) Transcendence.Arith.Scl.Rules.Scale.one
                            (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                    (Transcendence.Arith.Scl.liftLt true ((1 : ℝ) * (2 : ℝ)⁻¹) ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹)
                      (Transcendence.Arith.Scl.Asym.realNLe ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹) (1 / 2 : ℝ) h)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) * (2 : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p31))
                        (Transcendence.Arith.Scl.Pack.atomM _p32) (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p31))
                            (Transcendence.Arith.Scl.Pack.atomP _p33) Transcendence.Arith.Scl.Rules.one_rule)
                          (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ((1 : ℝ) * (2 : ℝ)⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p33)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p32))
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (2 : ℝ)⁻¹) (1 : ℝ) false (nat_lit 1)
                              (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.mul (1 : ℝ) (2 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 1)
                                false (nat_lit 1) (nat_lit 2) Transcendence.Arith.Scl.Rules.Scale.one
                                (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p23)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p21)
                    (Transcendence.Arith.Scl.Pack.atomP _p22))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹) (B p ^ (200 : ℕ))⁻¹
                        false (nat_lit 2) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (200 : ℕ))⁻¹ false (nat_lit 2)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (B p ^ (200 : ℕ))⁻¹
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p35))
                      (Transcendence.Arith.Scl.Pack.atomM _p36) (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p35))
                          (Transcendence.Arith.Scl.Pack.atomP _p37)
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero ((1 : ℝ) * (2 : ℝ)⁻¹)
                            ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                              ((1 : ℝ) * (2 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((1 : ℝ) * (2 : ℝ)⁻¹)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p31))
                                (Transcendence.Arith.Scl.Pack.atomM _p32) (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p31))
                                    (Transcendence.Arith.Scl.Pack.atomP _p33) Transcendence.Arith.Scl.Rules.one_rule)
                                  (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ)
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ((1 : ℝ) * (2 : ℝ)⁻¹))
                                    (Transcendence.Arith.Scl.Pack.atomM _p33)
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                      (Transcendence.Arith.Scl.Pack.atomP _p32))
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (2 : ℝ)⁻¹) (1 : ℝ) false
                                      (nat_lit 1) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.mul (1 : ℝ) (2 : ℝ)⁻¹ false (nat_lit 1)
                                        (nat_lit 1) false (nat_lit 1) (nat_lit 2)
                                        Transcendence.Arith.Scl.Rules.Scale.one
                                        (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                                (Eq.refl true)))
                            (Transcendence.Arith.Scl.Asym.realNLe ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹) (1 / 2 : ℝ) h)))
                        (Transcendence.Arith.Scl.Pack.ofEq ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (200 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.atomM _p37)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p36))
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * (B p ^ (200 : ℕ))⁻¹)
                            (B p ^ (200 : ℕ))⁻¹ false (nat_lit 2) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (200 : ℕ))⁻¹ false (nat_lit 2)
                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))
                      (Eq.refl true))))))
            (Eq.refl true))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 197)
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2)) _p16
            Transcendence.Arith.Scl.Rules.one_rule))
        (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
          (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))))
          (Transcendence.Arith.Scl.Pack.atomM _p4) (Transcendence.Arith.Scl.Pack.atomM _p3)
          (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).1)))
    (Eq.refl true)
)
    linarith only [(le_div_iff₀ hp).mp hs, mul_le_mul_of_nonneg_right hsmall hp.le]
  have := (mul_le_mul_of_nonneg_left hl p.W_pos.le).trans ((p.Kin_diagonal P).trans hI)
  exact (not_le_of_gt (show p.B ^ 4 < p.W * (P 0 / 2) by exact (
Classical.byContradiction fun (h_1 : ¬B p ^ (4 : ℕ) < B p ^ (5000 : ℕ) * (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ))) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 24651920));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))⁻¹) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ) * (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ)))) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ))) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹)) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ))) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
      _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2)) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.full _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p26 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.full _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ))) _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.full _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.atomP _p20;
  let _p41 := Transcendence.Arith.Scl.Pack.atomP _p17;
  let _p42 := Transcendence.Arith.Scl.Pack.atomM _p37;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ) * (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p24)
                (Transcendence.Arith.Scl.Pack.atomP _p21)
                (Transcendence.Arith.Scl.liftLe true (B p ^ (5000 : ℕ) * (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ)))
                  (B p ^ (4 : ℕ))
                  (Transcendence.Arith.Scl.Asym.realNLt (B p ^ (4 : ℕ))
                    (B p ^ (5000 : ℕ) * (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ))) h_1)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ))
                        (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ))).1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                          (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                                (Transcendence.Arith.Scl.Pack.atomP _p28) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p28))
                              (Transcendence.Arith.Scl.Pack.atomP _p27)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (B_ge p)))
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p30))
                      (Transcendence.Arith.Scl.Pack.atomM _p32) (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p30))
                          (Transcendence.Arith.Scl.Pack.atomP _p31)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (B p ^ (2 : ℕ))⁻¹
                            (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).2.1
                              ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                                    (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                                          (Transcendence.Arith.Scl.Pack.atomP _p28)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p28))
                                        (Transcendence.Arith.Scl.Pack.atomP _p27)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                          (nat_lit 10000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (B_ge p))))
                            h))
                        (Transcendence.Arith.Scl.Pack.ofEqRev (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                            (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p31)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p32))
                          (Transcendence.Arith.Scl.Rules.Scale.linear (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹)
                            (WithLp.ofLp P (0 : Fin (2 : ℕ))) false (nat_lit 1) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.right (WithLp.ofLp P (0 : Fin (2 : ℕ))) (2 : ℝ)⁻¹ false
                              (nat_lit 1) (nat_lit 2)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                      (Eq.refl true))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 2122417)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                (Transcendence.Arith.Scl.Pack.atomP _p39) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 2122417)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p39) (Transcendence.Arith.Scl.Pack.atomP _p37)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p33))
                (Transcendence.Arith.Scl.Pack.atomP _p34)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).1))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p40)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (4 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p40)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 5000)
                  (Transcendence.Arith.Scl.Pack.atomM _p20))
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2))
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                  _p41)
                (Transcendence.Arith.Scl.Pack.atomP _p18)
                (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 2)))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 639199)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p42 _p41
                (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 159807)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p38)
                (Transcendence.Arith.Scl.Pack.atomP _p16)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 159807)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p17))
                  (Transcendence.Arith.Scl.Pack.atomM _p36))
                (Transcendence.Arith.Scl.Pack.atomP _p38)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 159807)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p35))
                (Transcendence.Arith.Scl.Pack.atomP _p36)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                  (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 2496)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p42)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p35))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 159807)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p16) _p40
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                    (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                          (Transcendence.Arith.Scl.Pack.atomP _p28) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p28))
                        (Transcendence.Arith.Scl.Pack.atomP _p27)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (B p ^ (2 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p34) (Transcendence.Arith.Scl.Pack.atomP _p19)
                (Transcendence.Arith.Scl.liftLe true (B p ^ (2 : ℕ))⁻¹ (WithLp.ofLp P (0 : Fin (2 : ℕ))) h
                  ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).2.1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                          (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                                (Transcendence.Arith.Scl.Pack.atomP _p28) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p28))
                              (Transcendence.Arith.Scl.Pack.atomP _p27)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (B_ge p)))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹)))
                  (Transcendence.Arith.Scl.Rules.L true
                    (B p ^ (5000 : ℕ) * (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ))))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹))
                    (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomM _p22))
                  (Transcendence.Arith.Scl.Pack.atomP _p24)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ))
                                            (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (B p ^ (5000 : ℕ))
                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) / (2 : ℝ))).1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                            (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                                  (Transcendence.Arith.Scl.Pack.atomP _p28) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p28))
                                (Transcendence.Arith.Scl.Pack.atomP _p27)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (B_ge p)))
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p30))
                        (Transcendence.Arith.Scl.Pack.atomM _p32) (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                            (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p30))
                            (Transcendence.Arith.Scl.Pack.atomP _p31)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (B p ^ (2 : ℕ))⁻¹
                              (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                              ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).2.1
                                ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      ((10 : ℝ) ^ (4 : ℕ))
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                                      (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p26))
                                            (Transcendence.Arith.Scl.Pack.atomP _p28)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                          ((10 : ℝ) ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p28))
                                          (Transcendence.Arith.Scl.Pack.atomP _p27)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                            (nat_lit 10000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                      (Eq.refl true))
                                    (B_ge p))))
                              h))
                          (Transcendence.Arith.Scl.Pack.ofEqRev (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                              (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p31)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p32))
                            (Transcendence.Arith.Scl.Rules.Scale.linear (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹)
                              (WithLp.ofLp P (0 : Fin (2 : ℕ))) false (nat_lit 1) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.right (WithLp.ofLp P (0 : Fin (2 : ℕ))) (2 : ℝ)⁻¹
                                false (nat_lit 1) (nat_lit 2)
                                (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                        (Eq.refl true))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2)))
                  (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 2))
                    (Transcendence.Arith.Scl.Pack.atomM _p19) (Transcendence.Arith.Scl.Pack.atomM _p18))
                  (Transcendence.Arith.Scl.Pack.atomP _p22)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true (WithLp.ofLp P (0 : Fin (2 : ℕ)) * (2 : ℝ)⁻¹)
                        (WithLp.ofLp P (0 : Fin (2 : ℕ))) false (nat_lit 1) (nat_lit 2)
                        (Transcendence.Arith.Scl.Rules.Scale.right (WithLp.ofLp P (0 : Fin (2 : ℕ))) (2 : ℝ)⁻¹ false
                          (nat_lit 1) (nat_lit 2)
                          (Transcendence.Arith.Scl.Rules.Scale.inv (2 : ℝ) false (nat_lit 2) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (B p ^ (2 : ℕ))⁻¹
                      (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                      ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (2 : ℕ))).2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                            (B p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                              (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                                    (Transcendence.Arith.Scl.Pack.atomP _p28) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p28))
                                  (Transcendence.Arith.Scl.Pack.atomP _p27)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                    (nat_lit 10000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (B_ge p))))
                      h)))))))))
    (Eq.refl true)
))) this

/-- At most one of the two gap packets can have small support. -/
theorem gap_unique (h : p.eta ≤ P 0) :
    p.B ^ 4 < p.Kup.support P ∨ p.B ^ 4 < p.Kdown.support P := by
  by_contra! hh
  linarith only [p.Kup_slope h hh.1, p.Kdown_slope h hh.2, p.g_pos]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
