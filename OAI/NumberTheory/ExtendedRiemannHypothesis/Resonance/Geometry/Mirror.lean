module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Data
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Mirror sites in the pulse
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open scoped Classical
open Reflection.Mirror

/-- Pulse input and controller sites are admissible for the mirror estimate. -/
theorem mirrorData {q : ℕ} (p : Params q) :
    MirrorData p.T p.K0sites p.Kinsites p.Ssites where
  one_le := by exact (
Classical.byContradiction fun (h : ¬(1 : ℝ) ≤ B p ^ (120 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 94371840));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.full _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.tail _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.atomP _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 35913732));
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ))) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.full _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.tail _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4456456));
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (120 : ℕ)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ))) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.full _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.atomP _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p21 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.full _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLT
          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7864320) (Transcendence.Arith.Scl.Rules.L true (B p)))
          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 7864320)
            (Transcendence.Arith.Scl.Pack.atomM _p4))
          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048577) _p6)
          (Transcendence.Arith.Scl.Pack.concludeLT
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7864320) (Transcendence.Arith.Scl.Rules.L true (B p)))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 7864320) (Transcendence.Arith.Scl.Pack.atomP _p10))
            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048577) (Transcendence.Arith.Scl.Pack.atomM _p12))
            (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLT
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ))))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ)))
                  (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p11))
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048577) (Transcendence.Arith.Scl.Pack.atomP _p12))
                (Transcendence.Arith.Scl.Pack.concludeLT
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                    (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ))))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomP _p16))
                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048577)
                    (Transcendence.Arith.Scl.Pack.atomM _p18))
                  (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.ofLT (B p ^ (120 : ℕ)) (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.atomM _p17) _p19
                      (Transcendence.Arith.Scl.Asym.realNLe (1 : ℝ) (B p ^ (120 : ℕ)) h))
                    (Transcendence.Arith.Scl.Pack.ofLT
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                        (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ))))
                      (Transcendence.Arith.Scl.RealTerm.add (B p ^ (120 : ℕ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                      (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ)))
                        (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p16))
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p17)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p19))
                      ((Transcendence.Arith.Scl.Rules.log_rules true (B p ^ (120 : ℕ))).2.1
                        (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (120 : ℕ)
                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 60))).1)))
                  (Eq.refl true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (Transcendence.Arith.Scl.Rules.L true (B p)))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 120)
                    (Transcendence.Arith.Scl.Pack.atomM _p10))
                  (Transcendence.Arith.Scl.Pack.atomP _p11)
                  (Transcendence.Arith.Scl.Rules.npowLit true (B p) (120 : ℕ) (Eq.refl true)).2.2.1)))
            (Eq.refl true)))
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 7864319)
          (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
            (Transcendence.Arith.Scl.Pack.atomM _p5) (Transcendence.Arith.Scl.Pack.atomP _p3)
            (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
              (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
              (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
              (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑(k p) : ℝ)
                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p) (k_ge p))
                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p21))
                  (Transcendence.Arith.Scl.Pack.atomM _p22) (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p21))
                        (Transcendence.Arith.Scl.Pack.atomP _p23) Transcendence.Arith.Scl.Rules.one_rule))
                    (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                      (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                        (Transcendence.Arith.Scl.Pack.atomM _p23))
                      (Transcendence.Arith.Scl.Pack.atomP _p22)
                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                  (Eq.refl true)))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 6815742)
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2)) _p6
            Transcendence.Arith.Scl.Rules.one_rule))
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 7864319)
          (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(k p) : ℝ))
            (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p3)
            (Transcendence.Arith.Scl.Pack.atomP _p4)
            (Transcendence.Arith.Scl.liftLe true (↑(k p) : ℝ) (B p) (k_le p)
              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑(k p) : ℝ)
                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p21))
                  (Transcendence.Arith.Scl.Pack.atomM _p22) (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p21))
                        (Transcendence.Arith.Scl.Pack.atomP _p23) Transcendence.Arith.Scl.Rules.one_rule))
                    (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                      (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                        (Transcendence.Arith.Scl.Pack.atomM _p23))
                      (Transcendence.Arith.Scl.Pack.atomP _p22)
                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                  (Eq.refl true))
                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (k p) (k_ge p))))))))
    (Eq.refl true)
)
  origin := by simp [K0sites]
  subset := Finset.subset_insert _ _
  upper := by simp [K0sites, p.W_pos.le]
  zero_cone P hP hcone := by
    intro x hx
    simp only [K0sites, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simpa [plane_inner] using (mul_nonneg hP.le p.W_pos.le)
    · simpa [plane_inner, ← add_mul] using
        mul_nonpos_of_nonpos_of_nonneg (show P 0 + P 1 ≤ 0 by linarith) p.W_pos.le
  same_support P _ hcone x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · refine ⟨0, by simp [K0sites], ?_⟩
      simp [plane_inner, lowerSite]
      linarith only [mul_le_mul_of_nonneg_left hcone p.W_pos.le]
    · exact ⟨x, hx', le_rfl⟩
  shared := p.zero_mem_Ssites
  lower := by
    have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
    intro x hx
    simp only [Ssites, common, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp [upTip, lowerSite, p.W_pos.le, pow_nonneg p.B_pos.le, he]
  axis := by
    have ht : p.T ≤ p.extent := by exact (
Classical.byContradiction fun (h : ¬B p ^ (120 : ℕ) ≤ B p ^ (6000 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7259824));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (6000 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ))) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.full _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.tail _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.full _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.atomP _p12;
  let _p25 := Transcendence.Arith.Scl.Pack.atomM _p21;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (6000 : ℕ)))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p13)
              (Transcendence.Arith.Scl.Pack.atomP _p11)
              (Transcendence.Arith.Scl.liftLt true (B p ^ (6000 : ℕ)) (B p ^ (120 : ℕ))
                (Transcendence.Arith.Scl.Asym.realNLe (B p ^ (120 : ℕ)) (B p ^ (6000 : ℕ)) h)
                ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (6000 : ℕ) (Eq.refl true)).2.1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                      (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                            (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p17))
                          (Transcendence.Arith.Scl.Pack.atomP _p16)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true))
                    (B_ge p))))))
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 624749)
            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
              (Transcendence.Arith.Scl.Pack.atomP _p23) Transcendence.Arith.Scl.Rules.one_rule)))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 624749)
            (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
              (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomP _p21)
              (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (6000 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 6000)
                  (Transcendence.Arith.Scl.Pack.atomM _p12))
                (Transcendence.Arith.Scl.Pack.atomP _p13)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (6000 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (120 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p11) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 120) _p24)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (120 : ℕ) (Eq.refl true)).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 47039)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p22)
              (Transcendence.Arith.Scl.Pack.atomP _p10)
              (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 47039)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p20))
                  (Transcendence.Arith.Scl.Pack.atomM _p19))
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 188159)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p25
                (Transcendence.Arith.Scl.Pack.atomP _p20) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 47039)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p18))
              (Transcendence.Arith.Scl.Pack.atomP _p19)
              (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 734)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p25)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p18))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 47039)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p10) _p24
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                          (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))))))
    (Eq.refl true)
)
    refine ⟨-p.extent, p.extent, neg_le_neg ht, ht, by simp [Ssites], by simp [Ssites], ?_⟩
    have hw : p.W ≤ p.extent := by exact (
Classical.byContradiction fun (h : ¬B p ^ (5000 : ℕ) ≤ B p ^ (6000 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1394064));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (6000 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ))) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.full _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.tail _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.full _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.atomP _p12;
  let _p25 := Transcendence.Arith.Scl.Pack.atomM _p21;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (6000 : ℕ)))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p13)
              (Transcendence.Arith.Scl.Pack.atomP _p11)
              (Transcendence.Arith.Scl.liftLt true (B p ^ (6000 : ℕ)) (B p ^ (5000 : ℕ))
                (Transcendence.Arith.Scl.Asym.realNLe (B p ^ (5000 : ℕ)) (B p ^ (6000 : ℕ)) h)
                ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (6000 : ℕ) (Eq.refl true)).2.1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                      (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                            (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p17))
                          (Transcendence.Arith.Scl.Pack.atomP _p16)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true))
                    (B_ge p))))))
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 106249)
            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
              (Transcendence.Arith.Scl.Pack.atomP _p23) Transcendence.Arith.Scl.Rules.one_rule)))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 106249)
            (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
              (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomP _p21)
              (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (6000 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 6000)
                  (Transcendence.Arith.Scl.Pack.atomM _p12))
                (Transcendence.Arith.Scl.Pack.atomP _p13)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (6000 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p11) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 5000) _p24)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ) (Eq.refl true)).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 7999)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p22)
              (Transcendence.Arith.Scl.Pack.atomP _p10)
              (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7999)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p20))
                  (Transcendence.Arith.Scl.Pack.atomM _p19))
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31999)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p25
                (Transcendence.Arith.Scl.Pack.atomP _p20) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 7999)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p18))
              (Transcendence.Arith.Scl.Pack.atomP _p19)
              (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 124)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p25)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p18))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7999)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p10) _p24
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                          (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))))))
    (Eq.refl true)
)
    have he : 0 ≤ p.extent := p.W_pos.le.trans hw
    simp [K0sites, he, hw, (neg_nonpos.mpr he).trans p.W_pos.le,
      (neg_nonpos.mpr p.W_pos.le).trans he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
