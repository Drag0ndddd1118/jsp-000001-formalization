module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Boost
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Depth transfer (t:transfer)

We conclude by unpacking the input bounds in units of c and applying
the localization result.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

namespace Tangent

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {D : Depth q E}
  {n : ℕ} {s : Setup p V n (ZMod q)}

private theorem cell_depth (hsup : D.Supports V) {U : Cell} {x : Sig n E (ZMod q)}
    (hx : Held V U x) : Deep p (lift D x) U.support :=
  fun j => (hsup (hx j)).mono fun P =>
    mul_le_of_le_one_left (U.support_nonneg P) (by exact (
Classical.byContradiction fun (h : ¬(Params.B p ^ (60 : ℕ))⁻¹ ≤ (1 : ℝ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 484));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.full _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.tail _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.full _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.tail _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.full _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 59)
          (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (Params.B p))
            (Transcendence.Arith.Scl.Pack.atomM _p5) (Transcendence.Arith.Scl.Pack.atomP _p3)
            (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ))
              (Transcendence.Arith.Scl.Rules.L true (Params.B p))
              (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ))
                (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
                (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑(Params.k p) : ℝ)
                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (Params.k p) (Params.k_ge p))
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
              (Transcendence.Arith.Scl.liftLe true (↑(Params.k p) : ℝ) (Params.B p) (Params.k_le p)
                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑(Params.k p) : ℝ)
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
                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (Params.k p) (Params.k_ge p)))))))
        (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ)))
          Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p4)
          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p2))
          (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ)))
            Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomP _p12)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11)) (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11))
                (Transcendence.Arith.Scl.Pack.atomP _p13)
                (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                  (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                    Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Rules.log_one_rule true))
                  (Transcendence.Arith.Scl.liftLt true (1 : ℝ) (Params.B p ^ (60 : ℕ))⁻¹
                    (Transcendence.Arith.Scl.Asym.realNLe (Params.B p ^ (60 : ℕ))⁻¹ (1 : ℝ) h)
                    Transcendence.Arith.Scl.Rules.one_rule)))
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p13) (Transcendence.Arith.Scl.Pack.atomM _p12)
                (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (60 : ℕ))).1))
            (Eq.refl true))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 59)
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2))
            (Transcendence.Arith.Scl.Pack.atomP _p5) Transcendence.Arith.Scl.Rules.one_rule))
        (Transcendence.Arith.Scl.Pack.ofEqRev
          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ)))
          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 60)
            (Transcendence.Arith.Scl.Pack.atomM _p3))
          (Transcendence.Arith.Scl.Pack.atomP _p4)
          (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (60 : ℕ) (Eq.refl true)).2.2.1)))
    (Eq.refl true)
))

private theorem context (hsup : D.Supports V) (hseed : s.Seeded D) : Context s D := by
  refine ⟨fun hx => cell_depth hsup hx, ?_⟩
  intro i h x hx hi hh
  have hband : Deep p (lift D x) (fun P => p.seedDep i P / p.c) :=
    fun j => (hseed hx hi hh j).mono fun _ => (mul_div_cancel₀ _ p.c_pos.ne').le
  refine ⟨hx.pos, hi, _, (cell_depth hsup hx.held).sup hband, ?_, ?_⟩
  · intro P
    apply le_max_of_le_left
    rw [mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
    exact max_le (p.Kcom.support_nonneg P) (p.Kcom_lower P)
  · intro P hp
    apply le_max_of_le_right
    rw [Params.seedDep, ite_eq_left ⟨hp.1, hp.2⟩, mul_assoc, mul_div_cancel_left₀ _ p.c_pos.ne']

end Tangent

/-- **Depth transfer** for the filtered pulse in a depth model. -/
public theorem depthTransfer : DepthTransfer := by
  intro q hq p E V n s D o ho hsup hseed
  exact (Tangent.context hsup hseed).boost ho

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
