module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Sector
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

/-- Inverse of the fixed split prime. -/
def ρ : ℝ := 1 / p.q

/-- Lower end of the clock interval. -/
def L : ℝ := 1 - ρ p

/-- Upper end of the clock interval. -/
def H : ℝ := 1 + 3 * ρ p

/-- Grid resolution and one-step slack. -/
def δ : ℝ := p.a / 100

/-- Convenient linear estimates for `linarith`. -/
lemma rates :
    0 < ρ p ∧ ρ p ≤ 1 / 1000 ∧
      0 < p.a ∧ p.a ≤ ρ p ∧ p.a ≤ p.b ∧
      L p = 1 - ρ p ∧ H p = 1 + 3 * ρ p ∧ δ p = p.a / 100 := by
  have hq_nat : 1000000 ≤ p.q := p.q_lower
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast hq_nat
  have hB_nat : 1 ≤ p.B := by have := p.B_lower; omega
  have hm_nat : 1 ≤ p.m := (Nat.one_le_pow 500 p.B hB_nat).trans p.m_lower
  have hk_nat : 1 ≤ p.k := by unfold Params.k; nlinarith
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast hk_nat
  have hρ1 : 0 < ρ p := by unfold ρ; positivity
  have hρ2 : ρ p ≤ 1 / 1000 := by
    unfold ρ
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ha1 : 0 < p.a := by unfold Params.a; positivity
  have ha2 : p.a ≤ ρ p := by
    unfold Params.a ρ
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hab : p.a ≤ p.b := by
    unfold Params.a Params.b
    have hqk : (0 : ℝ) < (p.q : ℝ) * p.k := by positivity
    rw [show 10 * (p.q : ℝ) * p.k = 10 * ((p.q : ℝ) * p.k) by ring,
      div_le_div_iff₀ (by positivity) hqk]
    nlinarith
  exact ⟨hρ1, hρ2, ha1, ha2, hab, rfl, rfl, rfl⟩

lemma two_k_mul_a : 2 * p.k * p.a = ρ p / 5 := by
  have hq : 0 < (p.q : ℝ) := by exact (
Classical.byContradiction fun (h : ¬(0 : ℝ) < (↑(Params.q p) : ℝ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000008));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.full _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.tail _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLE (↑(Params.q p) : ℝ) Transcendence.Arith.Scl.RealTerm.zero
          (Transcendence.Arith.Scl.Pack.atomM _p3)
          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p2))
          (Transcendence.Arith.Scl.Asym.realNLt (0 : ℝ) (↑(Params.q p) : ℝ) h))
        (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
          (↑(1000000 : ℕ) : ℝ)
          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000) (Transcendence.Arith.Scl.Pack.atomM _p5))
          (Transcendence.Arith.Scl.Pack.atomP _p4)
          (Transcendence.Arith.Scl.RealTerm.eqGe (↑(1000000 : ℕ) : ℝ)
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2))
            (Transcendence.Arith.Scl.Pack.atomP _p5) Transcendence.Arith.Scl.Rules.one_rule))
        (Transcendence.Arith.Scl.Pack.ofLE (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
          (Transcendence.Arith.Scl.Pack.atomM _p4) (Transcendence.Arith.Scl.Pack.atomP _p3)
          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p)))))
    (Eq.refl true)
)
  have hk : 0 < (p.k : ℝ) := by exact (
Classical.byContradiction fun (h : ¬(0 : ℝ) < (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.B p ^ (500 : ℕ)) : ℝ)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.full _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.full _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.tail _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.tail _p2;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) * (↑(Params.m p) : ℝ)) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.full _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p1))
        (Transcendence.Arith.Scl.Pack.atomP _p2)
        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
              (↑(Params.q p) : ℝ)
              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                      (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                      (Transcendence.Arith.Scl.Pack.atomM _p6))
                    (Transcendence.Arith.Scl.Pack.atomP _p5)
                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                (Eq.refl true))
              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLE (↑(Params.B p ^ (500 : ℕ)) : ℝ) Transcendence.Arith.Scl.RealTerm.zero
          (Transcendence.Arith.Scl.Pack.atomM _p7)
          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
          (Transcendence.Arith.Scl.chainWW (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
            Transcendence.Arith.Scl.RealTerm.zero
            (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p) (Params.lower p).2.2.1)
            (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
              (Transcendence.Arith.Scl.revLt
                (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ))
                Transcendence.Arith.Scl.RealTerm.zero ((↑(Params.B p) : ℝ) * (↑(Params.m p) : ℝ))
                ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ) (↑(Params.m p) : ℝ)).1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                    (↑(Params.B p) : ℝ)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                        (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                              (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p6))
                            (Transcendence.Arith.Scl.Pack.atomP _p5)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                (Transcendence.Arith.Scl.Pack.concludeLE ((↑(Params.B p) : ℝ) * (↑(Params.m p) : ℝ))
                  Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomP _p10)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9)) (nat_lit 3)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.ofLE ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                      Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p11)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p9))
                      (Transcendence.Arith.Scl.chainWW ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)) Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.RealTerm.eqGe ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                          ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Params.B p) : ℝ) (↑((4 : ℕ) * Params.m p) : ℝ)
                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                            (Transcendence.Arith.Scl.Monomial.Proof.join
                              ((↑(Params.B p) : ℝ) * (↑((4 : ℕ) * Params.m p) : ℝ))
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                              ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.B p) : ℝ)
                                (↑((4 : ℕ) * Params.m p) : ℝ) ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.B p) : ℝ) (1 : ℝ)
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                  (Transcendence.Arith.Scl.Monomial.Proof.left
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))
                              (Transcendence.Arith.Scl.Monomial.Proof.merge (↑((4 : ℕ) * Params.m p) : ℝ)
                                (↑(Params.B p) : ℝ) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                                (Transcendence.Arith.Scl.Monomial.Proof.takeR (↑(Params.B p) : ℝ)
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) (1 : ℝ)
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                  (Transcendence.Arith.Scl.Monomial.Proof.right
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))))
                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                              ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                            (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                        (Transcendence.Arith.Scl.chainWW ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ) Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))
                          (Transcendence.Arith.Scl.Asym.realNLt (0 : ℝ) (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ) h))))
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((↑(Params.B p) : ℝ) * (↑(Params.m p) : ℝ)))
                      ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.scaleM ((↑(Params.B p) : ℝ) * (↑(Params.m p) : ℝ)) (nat_lit 4)
                        (Transcendence.Arith.Scl.Pack.atomM _p10))
                      (Transcendence.Arith.Scl.Pack.atomP _p11)
                      (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Params.B p) : ℝ)
                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((↑(Params.B p) : ℝ) * (↑(Params.m p) : ℝ)))
                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                          ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                        (Transcendence.Arith.Scl.Monomial.Proof.scale (↑(Params.B p) : ℝ) (nat_lit 4)
                          (↑(Params.m p) : ℝ) ((↑(Params.B p) : ℝ) * (↑(Params.m p) : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.rfl' ((↑(Params.B p) : ℝ) * (↑(Params.m p) : ℝ))))
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                          (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false (nat_lit 4)
                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ)))))))
                  (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.ofEqRev ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
          (Transcendence.Arith.Scl.Pack.atomM _p2) (Transcendence.Arith.Scl.Pack.atomP _p7)
          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))
    (Eq.refl true)
)
  unfold Params.a ρ
  field_simp
  ring

lemma cum_slack {i : ℕ} (hi : i ≤ 2 * p.k) :
    0 ≤ i * δ p ∧ i * δ p ≤ ρ p / 100 := by
  have hi' : (i : ℝ) ≤ 2 * p.k := by exact_mod_cast hi
  unfold δ
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg (by linarith only [rates p]) (by norm_num))
  · have h := mul_le_mul_of_nonneg_right hi' (rates p).2.2.1.le
    rw [two_k_mul_a] at h
    linarith only [h, (rates p).1]

lemma M_large : 1000 ≤ p.M := by exact (
Classical.byContradiction fun (h : ¬(1000 : ℝ) ≤ Params.M p) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000000008));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.full _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.tail _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.atomP _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004004));
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.full _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.tail _p11;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLT (Params.M p) (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
          (Transcendence.Arith.Scl.Pack.atomM _p3) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1000) _p6)
          (Transcendence.Arith.Scl.chainSW (Params.M p) (1000 : ℝ)
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
            (Transcendence.Arith.Scl.Asym.realNLe (1000 : ℝ) (Params.M p) h)
            (Transcendence.Arith.Scl.RealTerm.eqLe (1000 : ℝ)
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
              (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000) (nat_lit 0)
                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
        (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) (1 : ℝ))
          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000000) (Transcendence.Arith.Scl.Pack.atomM _p5))
          (Transcendence.Arith.Scl.Pack.atomP _p4)
          (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) (1 : ℝ))
            ((1000 : ℝ) * (↑(Params.q p) : ℝ))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1000000000) (Transcendence.Arith.Scl.Pack.atomP _p12))
            (Transcendence.Arith.Scl.Pack.atomM _p10) (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                  (↑(Params.q p) : ℝ)
                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                    (Transcendence.Arith.Scl.Pack.atomM _p12))
                  (Transcendence.Arith.Scl.Pack.atomP _p11)
                  (Transcendence.Arith.Scl.chainWW (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑(1000000 : ℕ) : ℝ)
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                        (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ))))
                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p)))))
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                  (Transcendence.Arith.Scl.Pack.atomM _p11))
                (Transcendence.Arith.Scl.Pack.atomP _p10)
                (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false
                  (nat_lit 1000) (nat_lit 0)
                  (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 1000)
                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
            (Eq.refl true))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999998999)
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2)) _p6
            Transcendence.Arith.Scl.Rules.one_rule))
        (Transcendence.Arith.Scl.Pack.ofLE ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
          (Transcendence.Arith.Scl.Pack.atomM _p4) (Transcendence.Arith.Scl.Pack.atomP _p3) (Params.M_lower p))))
    (Eq.refl true)
)

/-- Sector geometry for a packet (fields of `Pitch` relevant to the angular estimates). -/
structure Frame where
  Ix : ClockSector
  Iy : ClockSector
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw

namespace Frame

variable {p} (c : Frame p)

/-- Slope gap between sectors for the bit and for the anchor. -/
def gap : ℝ := c.Iy.lo - c.Ix.hi

lemma gap_pos : 0 < c.gap :=
  (one_div_pos.mpr (by linarith only [M_large p])).trans_le c.triple.mg

/-- The other coordinate vector defining the clock `s / ℓ`. -/
def normal : Plane :=
  c.gap⁻¹ • (EuclideanSpace.single 1 1 - c.Ix.hi • axis)

/-- Normal representing the lag functional. -/
def normalLag (t : ℝ) : Plane := axis - t • c.normal

/-- Coordinate adapted to the slope gap. -/
def ell (P : Plane) : ℝ := ⟪c.normal, P⟫

/-- Linear functional comparing angular time to `t`. -/
def lag (t : ℝ) (P : Plane) : ℝ := P 0 - t * c.ell P

lemma normal_1 : c.normal 1 = c.gap⁻¹ := by
  simp [normal]

lemma normal_ne : c.normal ≠ 0 := by
  intro h
  have he := c.normal_1
  rw [h] at he
  exact (inv_pos.mpr c.gap_pos).ne he

lemma normalLag_ne (t : ℝ) : c.normalLag t ≠ 0 := by
  intro h
  have hf := congrArg (fun P : Plane ↦ P 1) h
  simp [normalLag, c.normal_1, c.gap_pos.ne'] at hf
  subst t
  have hf := congrArg (fun P : Plane ↦ P 0) h
  simp [normalLag] at hf

lemma ell_eq (P : Plane) : c.ell P = (P 1 - c.Ix.hi * P 0) / c.gap := by
  simp [ell, normal, real_inner_smul_left, inner_sub_left,
    EuclideanSpace.inner_single_left]
  ring

lemma lag_inner (t : ℝ) (P : Plane) : ⟪c.normalLag t, P⟫ = c.lag t P := by
  rw [normalLag, inner_sub_left, real_inner_smul_left, axis_inner]
  rfl

lemma ell_add (P Q : Plane) : c.ell (P + Q) = c.ell P + c.ell Q :=
  inner_add_right ..

lemma lag_add (t : ℝ) (P Q : Plane) : c.lag t (P + Q) = c.lag t P + c.lag t Q := by
  simp only [← lag_inner, inner_add_right]

lemma lag_sep (t t' : ℝ) (P : Plane) :
    c.lag t P = c.lag t' P + (t' - t) * c.ell P := by
  unfold lag
  ring

lemma abs_ell_le (P : Plane) : |c.ell P| ≤ p.M ^ 3 * ‖P‖ := by
  have ha : |c.Ix.hi| ≤ p.M :=
    abs_le.mpr ⟨c.triple.Mx.1.trans c.Ix.sep.le, c.triple.Mx.2⟩
  have hg : 1 / p.M ≤ c.gap := c.triple.mg
  have hx (i : Fin 2) : |P i| ≤ ‖P‖ := PiLp.norm_apply_le P i
  rw [c.ell_eq]
  exact (
Classical.byContradiction
  fun
    (h :
      ¬|(WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) / gap c| ≤
          Params.M p ^ (3 : ℕ) * ‖P‖) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))| _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.full _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.tail _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.atomM _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (1 : Fin (2 : ℕ))) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.full _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.tail _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.tail _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.atomP _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.atomM _p8;
  let _p13 := Transcendence.Arith.Scl.Pack.atomP _p9;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (1000 : ℝ) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.full _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      |(WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹| _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.full _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.atomM _p9;
  let _p23 := Transcendence.Arith.Scl.Pack.atomP _p8;
  let _p24 := Transcendence.Arith.Scl.Pack.atomM _p10;
  let _p25 := Transcendence.Arith.Scl.Pack.atomP _p3;
  let _p26 := Transcendence.Arith.Scl.Pack.atomP _p2;
  let _p27 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 35760));
  let _p28 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))) _p27;
  let _p29 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖)) _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p29;
  let _p31 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ))) _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖P‖) _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) _p32;
  let _p34 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      _p33;
  let _p35 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p34;
  let _p36 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p35;
  let _p37 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹) _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (gap c)) _p39;
  let _p41 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹)) _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹) _p41;
  let _p43 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (1 : Fin (2 : ℕ))|)
      _p42;
  let _p44 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (1 : Fin (2 : ℕ))))
      _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.full _p44;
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
  let _p63 := Transcendence.Arith.Scl.Pack.atomP _p59;
  let _p64 := Transcendence.Arith.Scl.Pack.atomP _p50;
  let _p65 := Transcendence.Arith.Scl.Pack.atomM _p59;
  let _p66 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p67 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p ^ (3 : ℕ) * ‖P‖) _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.full _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.tail _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.atomM _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.Slots.cons |‖P‖| (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons ‖P‖ _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.full _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.tail _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.atomM _p68;
  let _p76 := Transcendence.Arith.Scl.Pack.atomP _p69;
  let _p77 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 47024));
  let _p78 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖)) _p77;
  let _p79 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
      _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p79;
  let _p81 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ))) _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖P‖) _p81;
  let _p83 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) _p82;
  let _p84 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      _p83;
  let _p85 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p84;
  let _p86 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹))
      _p85;
  let _p87 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p86;
  let _p88 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹) _p88;
  let _p90 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        |(WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹|)
      _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p90;
  let _p92 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true |ClockSector.hi (Ix c)|) _p91;
  let _p93 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (ClockSector.hi (Ix c))) _p92;
  let _p94 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹)) _p93;
  let _p95 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (gap c)) _p94;
  let _p96 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹) _p95;
  let _p97 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
      _p96;
  let _p98 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))) _p97;
  let _p99 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
      _p98;
  let _p100 := Transcendence.Arith.Scl.Pack.full _p99;
  let _p101 := Transcendence.Arith.Scl.Pack.tail _p100;
  let _p102 := Transcendence.Arith.Scl.Pack.tail _p101;
  let _p103 := Transcendence.Arith.Scl.Pack.tail _p102;
  let _p104 := Transcendence.Arith.Scl.Pack.tail _p103;
  let _p105 := Transcendence.Arith.Scl.Pack.tail _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.tail _p105;
  let _p107 := Transcendence.Arith.Scl.Pack.tail _p106;
  let _p108 := Transcendence.Arith.Scl.Pack.tail _p107;
  let _p109 := Transcendence.Arith.Scl.Pack.atomP _p108;
  let _p110 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p111 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p110;
  let _p112 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
      _p111;
  let _p113 := Transcendence.Arith.Scl.Pack.full _p112;
  let _p114 := Transcendence.Arith.Scl.Pack.tail _p113;
  let _p115 := Transcendence.Arith.Scl.Pack.tail _p114;
  let _p116 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16));
  let _p117 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p116;
  let _p118 := Transcendence.Arith.Scl.Pack.full _p117;
  let _p119 := Transcendence.Arith.Scl.Pack.tail _p118;
  let _p120 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 3400));
  let _p121 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p120;
  let _p122 := Transcendence.Arith.Scl.Pack.full _p121;
  let _p123 := Transcendence.Arith.Scl.Pack.tail _p122;
  let _p124 := Transcendence.Arith.Scl.Pack.tail _p108;
  let _p125 := Transcendence.Arith.Scl.Pack.tail _p124;
  let _p126 := Transcendence.Arith.Scl.Pack.tail _p125;
  let _p127 := Transcendence.Arith.Scl.Pack.tail _p126;
  let _p128 := Transcendence.Arith.Scl.Pack.tail _p127;
  let _p129 := Transcendence.Arith.Scl.Pack.tail _p128;
  let _p130 := Transcendence.Arith.Scl.Pack.tail _p129;
  let _p131 := Transcendence.Arith.Scl.Pack.tail _p130;
  let _p132 := Transcendence.Arith.Scl.Pack.tail _p131;
  let _p133 := Transcendence.Arith.Scl.Pack.tail _p132;
  let _p134 := Transcendence.Arith.Scl.Pack.tail _p133;
  let _p135 := Transcendence.Arith.Scl.Pack.tail _p134;
  let _p136 := Transcendence.Arith.Scl.Pack.tail _p135;
  let _p137 := Transcendence.Arith.Scl.Pack.tail _p136;
  let _p138 := Transcendence.Arith.Scl.Pack.atomP _p134;
  let _p139 := Transcendence.Arith.Scl.Pack.atomM _p134;
  let _p140 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 32));
  let _p141 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      |(WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹| _p140;
  let _p142 := Transcendence.Arith.Scl.Pack.Slots.cons ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))) _p141;
  let _p143 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
      _p142;
  let _p144 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p ^ (3 : ℕ) * ‖P‖) _p143;
  let _p145 := Transcendence.Arith.Scl.Pack.full _p144;
  let _p146 := Transcendence.Arith.Scl.Pack.tail _p145;
  let _p147 := Transcendence.Arith.Scl.Pack.tail _p146;
  let _p148 := Transcendence.Arith.Scl.Pack.tail _p147;
  let _p149 := Transcendence.Arith.Scl.Pack.tail _p148;
  let _p150 := Transcendence.Arith.Scl.Pack.atomP _p149;
  let _p151 := Transcendence.Arith.Scl.Pack.atomM _p149;
  let _p152 := Transcendence.Arith.Scl.Pack.atomP _p147;
  let _p153 := Transcendence.Arith.Scl.Pack.atomM _p146;
  let _p154 := Transcendence.Arith.Scl.Pack.atomM _p148;
  let _p155 := Transcendence.Arith.Scl.Pack.atomM _p147;
  let _p156 := Transcendence.Arith.Scl.Pack.atomP _p145;
  let _p157 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 52));
  let _p158 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      |(WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹| _p157;
  let _p159 :=
    Transcendence.Arith.Scl.Pack.Slots.cons |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
      _p158;
  let _p160 := Transcendence.Arith.Scl.Pack.Slots.cons |Params.M p ^ (3 : ℕ) * ‖P‖| _p159;
  let _p161 := Transcendence.Arith.Scl.Pack.Slots.cons ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))) _p160;
  let _p162 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
      _p161;
  let _p163 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p ^ (3 : ℕ) * ‖P‖) _p162;
  let _p164 := Transcendence.Arith.Scl.Pack.full _p163;
  let _p165 := Transcendence.Arith.Scl.Pack.tail _p164;
  let _p166 := Transcendence.Arith.Scl.Pack.tail _p165;
  let _p167 := Transcendence.Arith.Scl.Pack.tail _p166;
  let _p168 := Transcendence.Arith.Scl.Pack.tail _p167;
  let _p169 := Transcendence.Arith.Scl.Pack.atomM _p168;
  let _p170 := Transcendence.Arith.Scl.Pack.tail _p168;
  let _p171 := Transcendence.Arith.Scl.Pack.tail _p170;
  let _p172 := Transcendence.Arith.Scl.Pack.atomM _p171;
  let _p173 := Transcendence.Arith.Scl.Pack.atomP _p166;
  let _p174 := Transcendence.Arith.Scl.Pack.atomM _p165;
  let _p175 := Transcendence.Arith.Scl.Pack.atomP _p168;
  let _p176 := Transcendence.Arith.Scl.Pack.atomP _p164;
  let _p177 := Transcendence.Arith.Scl.Pack.atomM _p170;
  let _p178 := Transcendence.Arith.Scl.Pack.atomP _p171;
  let _p179 := Transcendence.Arith.Scl.Pack.atomM _p166;
  let _p180 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (1 : Fin (2 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p181 := Transcendence.Arith.Scl.Pack.Slots.cons |WithLp.ofLp P (1 : Fin (2 : ℕ))| _p180;
  let _p182 := Transcendence.Arith.Scl.Pack.full _p181;
  let _p183 := Transcendence.Arith.Scl.Pack.tail _p182;
  let _p184 :=
    Transcendence.Arith.Scl.Pack.Slots.cons |(gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))|
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p185 := Transcendence.Arith.Scl.Pack.Slots.cons ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))) _p184;
  let _p186 := Transcendence.Arith.Scl.Pack.full _p185;
  let _p187 := Transcendence.Arith.Scl.Pack.tail _p186;
  let _p188 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4));
  let _p189 := Transcendence.Arith.Scl.Pack.full _p188;
  Transcendence.Arith.Scl.splitGuard Transcendence.Arith.Scl.RealTerm.zero
    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹)
    (fun
        (h_1 :
          Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹)) ↦
      Transcendence.Arith.Scl.splitGuard |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
        (fun (h_2 : Transcendence.Arith.Scl.RealTerm.le |‖P‖| Transcendence.Arith.Scl.RealTerm.zero) ↦
          Transcendence.Arith.Scl.Pack.finish
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLE |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))|
                Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p2)
                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
                (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero
                  |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))|
                  (Transcendence.Arith.Scl.revLt
                    (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero
                      |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                    Transcendence.Arith.Scl.RealTerm.zero |WithLp.ofLp P (0 : Fin (2 : ℕ))|
                    (Transcendence.Arith.Scl.Rules.mulAbs true (ClockSector.hi (Ix c))
                          (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                    (Transcendence.Arith.Scl.chainWW |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                      Transcendence.Arith.Scl.RealTerm.zero (hx (0 : Fin (2 : ℕ)))
                      (Transcendence.Arith.Scl.chainWW ‖P‖ |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.1 h_2)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLT (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                  Transcendence.Arith.Scl.RealTerm.zero _p4
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
                  (Transcendence.Arith.Scl.Pack.concludeLT (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                    Transcendence.Arith.Scl.RealTerm.zero _p11
                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p7)) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLE (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                        Transcendence.Arith.Scl.RealTerm.zero _p12
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p7))
                        (Transcendence.Arith.Scl.chainWW (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                          |WithLp.ofLp P (1 : Fin (2 : ℕ))| Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.1
                          (Transcendence.Arith.Scl.chainWW |WithLp.ofLp P (1 : Fin (2 : ℕ))| ‖P‖
                            Transcendence.Arith.Scl.RealTerm.zero (hx (1 : Fin (2 : ℕ)))
                            (Transcendence.Arith.Scl.chainWW ‖P‖ |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.1 h_2))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p7)) _p13
                          (Transcendence.Arith.Scl.RealTerm.notLe
                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                            Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.revLe
                              (Transcendence.Arith.Scl.RealTerm.le
                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                Transcendence.Arith.Scl.RealTerm.zero)
                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹)
                              Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.skipGuard
                                (Transcendence.Arith.Scl.RealTerm.le
                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                  Transcendence.Arith.Scl.RealTerm.zero)
                                (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero (gap c)⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.le
                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                    (gap c)⁻¹)
                                  Transcendence.Arith.Scl.RealTerm.zero)
                                (Transcendence.Arith.Scl.Rules.mul_rules true
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                (gap c)⁻¹).2.2.2.2.2.2.1
                                (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (gap c)⁻¹
                                  ((Transcendence.Arith.Scl.Rules.inv_rules true (gap c)).2.1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((1 : ℝ) * (Params.M p)⁻¹) (gap c)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (Params.M p)⁻¹ ((1 : ℝ) * (Params.M p)⁻¹)
                                        ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).2.1
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (1000 : ℝ) (Params.M p)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p15))
                                              (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                  (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                    (nat_lit 1000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                              (Eq.refl true))
                                            (M_large p)))
                                        (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹)
                                            (Params.M p)⁻¹ false (nat_lit 1) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false
                                              (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))
                                      hg))))
                              (Transcendence.Arith.Scl.RealTerm.notLe
                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                  (gap c)⁻¹)
                                Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.revEq
                                  (Transcendence.Arith.Scl.RealTerm.le
                                    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹)
                                    Transcendence.Arith.Scl.RealTerm.zero)
                                  |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹|
                                  (Transcendence.Arith.Scl.RealTerm.neg
                                    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹))
                                  (Transcendence.Arith.Scl.Rules.abs_rules true
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                (gap c)⁻¹)).2.2.2.2.1
                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                    (Transcendence.Arith.Scl.RealTerm.neg
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹))
                                    |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹|
                                    (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.atomM _p20)
                                    (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                        (Transcendence.Arith.Scl.Pack.atomP _p21) h_1)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹|
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                        (Transcendence.Arith.Scl.Pack.atomP _p20)
                                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                          (Params.M p ^ (3 : ℕ) * ‖P‖)
                                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹|
                                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ))
                                                        ‖P‖).2.2.2.2.1
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                                  (Eq.refl true)).1
                                              (Transcendence.Arith.Scl.RealTerm.weaken
                                                Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (1000 : ℝ) (Params.M p)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                        (1000 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                          false (nat_lit 1000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                    (Eq.refl true))
                                                  (M_large p))))
                                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                              |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                              (Transcendence.Arith.Scl.Rules.abs_rules true
                                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                              (hx (0 : Fin (2 : ℕ)))))
                                          (Transcendence.Arith.Scl.Asym.realNLe
                                            |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                                gap c|
                                            (Params.M p ^ (3 : ℕ) * ‖P‖) h))))
                                    (Eq.refl true)))))))
                        (Transcendence.Arith.Scl.Pack.ofEq
                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                            (Transcendence.Arith.Scl.RealTerm.neg
                              (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                          _p22 (Transcendence.Arith.Scl.Pack.addP _p23 _p24)
                          (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.neg (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                  |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))|
                  (Transcendence.Arith.Scl.Pack.negM (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) _p25)
                  _p26
                  (Transcendence.Arith.Scl.Rules.abs_rules true
                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.1)))
            (Eq.refl true))
        fun (h_2 : Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero |‖P‖|) ↦
        Transcendence.Arith.Scl.splitGuard (Params.M p ^ (3 : ℕ) * ‖P‖)
          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
          (fun
              (h :
                Transcendence.Arith.Scl.RealTerm.le (Params.M p ^ (3 : ℕ) * ‖P‖)
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))) ↦
            Transcendence.Arith.Scl.Pack.finish
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹))
                          (Transcendence.Arith.Scl.Rules.L true (gap c)) (Transcendence.Arith.Scl.Pack.atomM _p48)
                          (Transcendence.Arith.Scl.Pack.atomP _p49)
                          (Transcendence.Arith.Scl.liftLe true ((1 : ℝ) * (Params.M p)⁻¹) (gap c) hg
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)⁻¹
                              ((1 : ℝ) * (Params.M p)⁻¹)
                              ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p)))
                              (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                                  false (nat_lit 1) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false (nat_lit 1)
                                    (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 2421)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p44))
                          (Transcendence.Arith.Scl.Pack.atomP _p62) Transcendence.Arith.Scl.Rules.one_rule)))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 2421)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (Transcendence.Arith.Scl.Pack.atomM _p62) _p63
                          (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                            (1 : ℝ) false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹)
                          (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p47) (Transcendence.Arith.Scl.Pack.atomP _p48)
                          (Transcendence.Arith.Scl.Rules.compareEq true ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹ false
                              (nat_lit 1) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false (nat_lit 1)
                                (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (1 : Fin (2 : ℕ))))
                          (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (1 : Fin (2 : ℕ))|)
                          (Transcendence.Arith.Scl.Pack.atomM _p45) (Transcendence.Arith.Scl.Pack.atomP _p46)
                          (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.2.2.2.2))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹)
                          (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p64)
                          (Transcendence.Arith.Scl.Pack.atomP _p47)
                          (Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).1)))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                            (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p50))
                          (Transcendence.Arith.Scl.Pack.atomP _p58)
                          (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.2.1))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                          (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (gap c)))
                            (Transcendence.Arith.Scl.Pack.atomM _p51) (Transcendence.Arith.Scl.Pack.atomM _p49)
                            (Transcendence.Arith.Scl.Rules.inv_rules true (gap c)).1))
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                            (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p55)
                            (Transcendence.Arith.Scl.Pack.atomP _p56)
                            (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000)
                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.atomM _p54))
                            (Transcendence.Arith.Scl.Pack.atomM _p53))
                          (Transcendence.Arith.Scl.Pack.atomP _p55)
                          (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                            (nat_lit 125) (Eq.refl true) (Eq.refl true))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p65
                          (Transcendence.Arith.Scl.Pack.atomP _p54) (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.atomM _p52))
                          (Transcendence.Arith.Scl.Pack.atomP _p53)
                          (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                            (Eq.refl true))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                            (nat_lit 594) _p65)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p52))
                          (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                              (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p56)
                          _p64
                          (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                              (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                    (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p17))
                                  (Transcendence.Arith.Scl.Pack.atomP _p16)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                              (Eq.refl true)))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                            (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.Pack.addM
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                            (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p58)
                            (Transcendence.Arith.Scl.Pack.atomM _p57))
                          (Transcendence.Arith.Scl.Pack.atomP _p60)
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2
                            ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                              (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                  |Params.M p|
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                    (Params.M p)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                      (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p15))
                                            (Transcendence.Arith.Scl.Pack.atomP _p17)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p17))
                                          (Transcendence.Arith.Scl.Pack.atomP _p16)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                            (nat_lit 1000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                      (Eq.refl true))
                                    (M_large p))
                                  (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                              h_2)))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofEq
                          (Transcendence.Arith.Scl.Rules.L true ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                          (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹)
                            (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (1 : Fin (2 : ℕ)))))
                          (Transcendence.Arith.Scl.Pack.atomM _p61)
                          (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p51)
                            (Transcendence.Arith.Scl.Pack.atomP _p45))
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (gap c)⁻¹
                                                    (WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.2.2.2.2.2.2.2.2.2.1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p67)) _p70
                              (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (Params.M p ^ (3 : ℕ) * ‖P‖)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                                  (Transcendence.Arith.Scl.Pack.atomP _p68)
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).1
                                    ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                            (Eq.refl true)).2.1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                        (Params.M p)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (1000 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                          (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p17))
                                              (Transcendence.Arith.Scl.Pack.atomP _p16)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                (nat_lit 1000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                          (Eq.refl true))
                                        (M_large p)))
                                    (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.revEq
                                        (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                                        |‖P‖| (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                        (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                          (Transcendence.Arith.Scl.RealTerm.neg ‖P‖) |‖P‖|
                                          (Transcendence.Arith.Scl.Pack.atomM _p73)
                                          (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p72))
                                              (Transcendence.Arith.Scl.Pack.atomP _p73)
                                              (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                                |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                                (Transcendence.Arith.Scl.Rules.abs_rules true
                                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                                (hx (0 : Fin (2 : ℕ)))))
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              |‖P‖|
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p72))
                                              (Transcendence.Arith.Scl.Pack.atomP _p74) h_2))
                                          (Eq.refl true))))))
                                (Transcendence.Arith.Scl.Pack.ofLE (Params.M p ^ (3 : ℕ) * ‖P‖)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                    ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                  _p75 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p76) h))
                              (Eq.refl true)))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                            (Transcendence.Arith.Scl.RealTerm.add
                              (Transcendence.Arith.Scl.Rules.L true ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                            (Transcendence.Arith.Scl.Pack.atomM _p60)
                            (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p61)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p63))
                            (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1)
                              (Params.M p ^ (3 : ℕ) * ‖P‖) ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                              ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).1
                                ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                    (Params.M p)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                      (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p15))
                                            (Transcendence.Arith.Scl.Pack.atomP _p17)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p17))
                                          (Transcendence.Arith.Scl.Pack.atomP _p16)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                            (nat_lit 1000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                      (Eq.refl true))
                                    (M_large p)))
                                (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                                  (Transcendence.Arith.Scl.revEq
                                    (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                                    |‖P‖| (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                    (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                    (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                      |‖P‖| (Transcendence.Arith.Scl.Pack.atomM _p73)
                                      (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72))
                                          (Transcendence.Arith.Scl.Pack.atomP _p73)
                                          (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                            |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                            (Transcendence.Arith.Scl.Rules.abs_rules true
                                                (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                            (hx (0 : Fin (2 : ℕ)))))
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72))
                                          (Transcendence.Arith.Scl.Pack.atomP _p74) h_2))
                                      (Eq.refl true)))))
                              h)))
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (1 : Fin (2 : ℕ))|)
                            (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p46)
                            (Transcendence.Arith.Scl.Pack.atomP _p57)
                            (Transcendence.Arith.Scl.liftLe true |WithLp.ofLp P (1 : Fin (2 : ℕ))| ‖P‖
                              (hx (1 : Fin (2 : ℕ)))
                              ((Transcendence.Arith.Scl.Rules.mulAbs true (gap c)⁻¹
                                      (WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                  |(gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))|
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p67)) _p70
                                    (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (Params.M p ^ (3 : ℕ) * ‖P‖)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                                        (Transcendence.Arith.Scl.Pack.atomP _p68)
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).1
                                          ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                                  (Eq.refl true)).2.1
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (1000 : ℝ) (Params.M p)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                    (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                      (nat_lit 1000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                (Eq.refl true))
                                              (M_large p)))
                                          (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖
                                            Transcendence.Arith.Scl.RealTerm.zero
                                            (Transcendence.Arith.Scl.revEq
                                              (Transcendence.Arith.Scl.RealTerm.le ‖P‖
                                                Transcendence.Arith.Scl.RealTerm.zero)
                                              |‖P‖| (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                              (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                (Transcendence.Arith.Scl.RealTerm.neg ‖P‖) |‖P‖|
                                                (Transcendence.Arith.Scl.Pack.atomM _p73)
                                                (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                    Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p72))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p73)
                                                    (Transcendence.Arith.Scl.chainWW
                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                      |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                                      (Transcendence.Arith.Scl.Rules.abs_rules true
                                                          (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                                      (hx (0 : Fin (2 : ℕ)))))
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p72))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p74) h_2))
                                                (Eq.refl true))))))
                                      (Transcendence.Arith.Scl.Pack.ofLE (Params.M p ^ (3 : ℕ) * ‖P‖)
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                        _p75 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p76) h))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Rules.abs_rules true
                                        ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.1))))))))))
              (Eq.refl true))
          fun
            (h_3 :
              Transcendence.Arith.Scl.RealTerm.lt
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                (Params.M p ^ (3 : ℕ) * ‖P‖)) ↦
          Transcendence.Arith.Scl.Pack.finish
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true |ClockSector.hi (Ix c)|)
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p107)
                        _p109
                        (Transcendence.Arith.Scl.Rules.weak_le true |ClockSector.hi (Ix c)| (Params.M p) ha
                          (Transcendence.Arith.Scl.Rules.abs_rules true (ClockSector.hi (Ix c))).1
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                              (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                                (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p112))
                                  (Transcendence.Arith.Scl.Pack.atomM _p115) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p112))
                                        (Transcendence.Arith.Scl.Pack.atomP _p114)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                            Transcendence.Arith.Scl.Rules.one_rule
                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                                (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                            (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p112))
                                        (Transcendence.Arith.Scl.Pack.atomP _p113)
                                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p117))
                                            (Transcendence.Arith.Scl.Pack.atomM _p119) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p117))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p118)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p121))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p122) (nat_lit 255)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 593)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p121))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p123)
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                            Transcendence.Arith.Scl.Rules.one_rule
                                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                                false (nat_lit 1) (nat_lit 0)
                                                                Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                            (nat_lit 1)))
                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p123))
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p122))
                                                        (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5)
                                                            (nat_lit 256) (nat_lit 594) (nat_lit 595) (Eq.refl true)
                                                            (Eq.refl true)).1))
                                                    (Eq.refl true))))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                  (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p118))
                                                (Transcendence.Arith.Scl.Pack.atomP _p119)
                                                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125)
                                                  (nat_lit 3) (nat_lit 5) (Eq.refl true))))
                                            (Eq.refl true))))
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
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                            (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p114))
                                          (Transcendence.Arith.Scl.Pack.atomM _p113))
                                        (Transcendence.Arith.Scl.Pack.atomP _p115)
                                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3)
                                          (nat_lit 2) (nat_lit 125) (Eq.refl true) (Eq.refl true)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000)
                                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                              (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                        (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                  (Eq.refl true))))))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2293)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p99))
                        (Transcendence.Arith.Scl.Pack.atomP _p137) Transcendence.Arith.Scl.Rules.one_rule)))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2293)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p137) _p138
                        (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (1 : ℝ) false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.Rules.L true (ClockSector.hi (Ix c)))
                          (Transcendence.Arith.Scl.Rules.L true |ClockSector.hi (Ix c)|)
                          (Transcendence.Arith.Scl.Pack.atomM _p106) (Transcendence.Arith.Scl.Pack.atomP _p107)
                          (Transcendence.Arith.Scl.Rules.abs_rules true (ClockSector.hi (Ix c))).2.2.2.2.2))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹)
                          (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p103) (Transcendence.Arith.Scl.Pack.atomP _p105)
                          (Transcendence.Arith.Scl.Rules.compareEq true ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹ false
                              (nat_lit 1) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false (nat_lit 1)
                                (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                        (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                        (Transcendence.Arith.Scl.Pack.atomM _p100) (Transcendence.Arith.Scl.Pack.atomP _p102)
                        (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2.2.2))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEq
                          (Transcendence.Arith.Scl.Rules.L true
                            |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹|)
                          (Transcendence.Arith.Scl.Rules.L true
                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                              (gap c)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p124) (Transcendence.Arith.Scl.Pack.atomP _p128)
                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹)).2.2.2.2.2))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹)
                          (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p109)
                          (Transcendence.Arith.Scl.Pack.atomP _p103)
                          (Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).1))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                          (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p108))
                        (Transcendence.Arith.Scl.Pack.atomP _p133)
                        (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.2.1))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (gap c)))
                          (Transcendence.Arith.Scl.Pack.atomM _p125) (Transcendence.Arith.Scl.Pack.atomM _p104)
                          (Transcendence.Arith.Scl.Rules.inv_rules true (gap c)).1))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                          (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p130)
                          (Transcendence.Arith.Scl.Pack.atomP _p131)
                          (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.atomM _p129))
                          (Transcendence.Arith.Scl.Pack.atomM _p127))
                        (Transcendence.Arith.Scl.Pack.atomP _p130)
                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                          (nat_lit 125) (Eq.refl true) (Eq.refl true))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p139
                          (Transcendence.Arith.Scl.Pack.atomP _p129) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.atomM _p126))
                          (Transcendence.Arith.Scl.Pack.atomP _p127)
                          (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                            (Eq.refl true))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (nat_lit 594) _p139)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p126))
                        (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                            (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p131)
                          _p109
                          (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                              (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                    (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p17))
                                  (Transcendence.Arith.Scl.Pack.atomP _p16)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                              (Eq.refl true)))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹))
                          (Transcendence.Arith.Scl.Rules.L true (gap c)) (Transcendence.Arith.Scl.Pack.atomM _p105)
                          (Transcendence.Arith.Scl.Pack.atomP _p104)
                          (Transcendence.Arith.Scl.liftLe true ((1 : ℝ) * (Params.M p)⁻¹) (gap c) hg
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)⁻¹
                              ((1 : ℝ) * (Params.M p)⁻¹)
                              ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p)))
                              (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                                  false (nat_lit 1) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false (nat_lit 1)
                                    (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p133)
                          (Transcendence.Arith.Scl.Pack.atomM _p132))
                        (Transcendence.Arith.Scl.Pack.atomP _p136)
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                            (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                |Params.M p|
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p))
                                (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                            h_2))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLT
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.Rules.L true
                            |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹|)
                          (Transcendence.Arith.Scl.Pack.atomM _p136) (Transcendence.Arith.Scl.Pack.atomP _p124)
                          (Transcendence.Arith.Scl.liftLt true (Params.M p ^ (3 : ℕ) * ‖P‖)
                            |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹|
                            (Transcendence.Arith.Scl.Asym.realNLe
                              |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                  gap c|
                              (Params.M p ^ (3 : ℕ) * ‖P‖) h)
                            ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).1
                              ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p)))
                              (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.revEq
                                  (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero) |‖P‖|
                                  (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                  (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                  (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                    |‖P‖| (Transcendence.Arith.Scl.Pack.atomM _p73)
                                    (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72))
                                        (Transcendence.Arith.Scl.Pack.atomP _p73)
                                        (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                          (hx (0 : Fin (2 : ℕ)))))
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72))
                                        (Transcendence.Arith.Scl.Pack.atomP _p74) h_2))
                                    (Eq.refl true))))))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.Rules.L true
                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                              (gap c)⁻¹))
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.L true
                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                          (Transcendence.Arith.Scl.Pack.atomM _p128)
                          (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p135)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p138))
                          (Transcendence.Arith.Scl.Rules.compareLe true false true (nat_lit 0) (nat_lit 1)
                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                              (gap c)⁻¹)
                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                            (Transcendence.Arith.Scl.RealTerm.notLe
                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹)
                              Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.revEq
                                (Transcendence.Arith.Scl.RealTerm.le
                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                    (gap c)⁻¹)
                                  Transcendence.Arith.Scl.RealTerm.zero)
                                |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                    (gap c)⁻¹|
                                (Transcendence.Arith.Scl.RealTerm.neg
                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                    (gap c)⁻¹))
                                (Transcendence.Arith.Scl.Rules.abs_rules true
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹)).2.2.2.2.1
                                (Transcendence.Arith.Scl.Pack.concludeLT
                                  (Transcendence.Arith.Scl.RealTerm.neg
                                    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹))
                                  |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹|
                                  (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.atomM _p20)
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                      (Transcendence.Arith.Scl.Pack.atomP _p21) h_1)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹|
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                      (Transcendence.Arith.Scl.Pack.atomP _p20)
                                      (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                        (Params.M p ^ (3 : ℕ) * ‖P‖)
                                        |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹|
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ))
                                                      ‖P‖).2.2.2.2.1
                                          ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                                (Eq.refl true)).1
                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                              Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (1000 : ℝ) (Params.M p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                      (1000 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                        false (nat_lit 1000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                  (Eq.refl true))
                                                (M_large p))))
                                          (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                            |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                            (Transcendence.Arith.Scl.Rules.abs_rules true
                                                (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                            (hx (0 : Fin (2 : ℕ)))))
                                        (Transcendence.Arith.Scl.Asym.realNLe
                                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                              gap c|
                                          (Params.M p ^ (3 : ℕ) * ‖P‖) h))))
                                  (Eq.refl true))))
                            (Transcendence.Arith.Scl.Pack.concludeLE
                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                (Transcendence.Arith.Scl.RealTerm.neg
                                  ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                              _p150
                              (Transcendence.Arith.Scl.Pack.scaleM
                                (Transcendence.Arith.Scl.RealTerm.neg
                                  ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.negM
                                  ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                  (Transcendence.Arith.Scl.Pack.atomP _p146)))
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (3 : ℕ) * ‖P‖)
                                    |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹|
                                    (Transcendence.Arith.Scl.Pack.atomM _p145)
                                    (Transcendence.Arith.Scl.Pack.atomP _p148)
                                    (Transcendence.Arith.Scl.Asym.realNLe
                                      |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                          gap c|
                                      (Params.M p ^ (3 : ℕ) * ‖P‖) h))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofEq
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹)
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                      _p151 (Transcendence.Arith.Scl.Pack.addP _p152 _p153)
                                      (Transcendence.Arith.Scl.Monomial.Proof.dist (gap c)⁻¹
                                        (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹)
                                        (Transcendence.Arith.Scl.RealTerm.add
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.join
                                          ((gap c)⁻¹ *
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹)
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            ((gap c)⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.merge (gap c)⁻¹
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            ((gap c)⁻¹ * (1 : ℝ))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (1 : ℝ))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              ((gap c)⁻¹ * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                            (Transcendence.Arith.Scl.Monomial.Proof.single
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                              ((gap c)⁻¹ * (1 : ℝ)) (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.right ((gap c)⁻¹ * (1 : ℝ)))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.merge
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            (gap c)⁻¹
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (1 : ℝ))
                                            ((gap c)⁻¹ * (1 : ℝ))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              ((gap c)⁻¹ * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                            (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                              (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ)) ((gap c)⁻¹ * (1 : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.left ((gap c)⁻¹ * (1 : ℝ))))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.add (gap c)⁻¹
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.neg (gap c)⁻¹
                                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                        (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofEq
                                    |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹|
                                    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹)
                                    _p154 _p150
                                    ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  (gap c)⁻¹)).2.2.2.1
                                      h_1))
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                      ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                    (Params.M p ^ (3 : ℕ) * ‖P‖)
                                    (Transcendence.Arith.Scl.Pack.scaleM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      (nat_lit 2) _p155)
                                    _p156 h_3)))
                              (Eq.refl true)))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEq
                        (Transcendence.Arith.Scl.Rules.L true
                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                        (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹)
                          (Transcendence.Arith.Scl.Rules.L true
                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                        (Transcendence.Arith.Scl.Pack.atomM _p135)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p125)
                          (Transcendence.Arith.Scl.Pack.atomP _p101))
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (gap c)⁻¹
                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p163)) _p169
                            (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (3 : ℕ) * ‖P‖)
                                    |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹|
                                    (Transcendence.Arith.Scl.Pack.atomM _p164)
                                    (Transcendence.Arith.Scl.Pack.atomP _p170)
                                    (Transcendence.Arith.Scl.Asym.realNLe
                                      |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                          gap c|
                                      (Params.M p ^ (3 : ℕ) * ‖P‖) h)))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofEq
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹)
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                      _p172 (Transcendence.Arith.Scl.Pack.addP _p173 _p174)
                                      (Transcendence.Arith.Scl.Monomial.Proof.dist (gap c)⁻¹
                                        (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹)
                                        (Transcendence.Arith.Scl.RealTerm.add
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.join
                                          ((gap c)⁻¹ *
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹)
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            ((gap c)⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.merge (gap c)⁻¹
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            ((gap c)⁻¹ * (1 : ℝ))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (1 : ℝ))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              ((gap c)⁻¹ * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                            (Transcendence.Arith.Scl.Monomial.Proof.single
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                              ((gap c)⁻¹ * (1 : ℝ)) (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.right ((gap c)⁻¹ * (1 : ℝ)))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.merge
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            (gap c)⁻¹
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (1 : ℝ))
                                            ((gap c)⁻¹ * (1 : ℝ))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              ((gap c)⁻¹ * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                            (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                              (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ)) ((gap c)⁻¹ * (1 : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.left ((gap c)⁻¹ * (1 : ℝ))))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.add (gap c)⁻¹
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.neg (gap c)⁻¹
                                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                        (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.RealTerm.neg
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                      |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                                      (Transcendence.Arith.Scl.Pack.negM
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        (Transcendence.Arith.Scl.Pack.atomP _p165))
                                      _p175
                                      (Transcendence.Arith.Scl.Rules.abs_rules true
                                              ((gap c)⁻¹ *
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))).2.2.1))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (3 : ℕ) * ‖P‖|
                                    (Params.M p ^ (3 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p167) _p176
                                    ((Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p ^ (3 : ℕ) * ‖P‖)).2.2.2.1
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ))
                                                    ‖P‖).2.2.2.2.1
                                        ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                              (Eq.refl true)).1
                                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                            (Params.M p)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (1000 : ℝ) (Params.M p)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                    (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                      (nat_lit 1000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                (Eq.refl true))
                                              (M_large p))))
                                        (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                          (hx (0 : Fin (2 : ℕ)))))))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofEq
                                      |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹|
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹)
                                      _p177 _p178
                                      ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                    (gap c)⁻¹)).2.2.2.1
                                        h_1))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    |Params.M p ^ (3 : ℕ) * ‖P‖|
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p163))
                                    (Transcendence.Arith.Scl.Pack.atomP _p167)
                                    ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                                      (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (Params.M p) |Params.M p|
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (1000 : ℝ) (Params.M p)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p15))
                                              (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                  (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                    (nat_lit 1000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                              (Eq.refl true))
                                            (M_large p))
                                          (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                      h_2))
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                      ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                    (Params.M p ^ (3 : ℕ) * ‖P‖)
                                    (Transcendence.Arith.Scl.Pack.scaleM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      (nat_lit 2) _p179)
                                    _p176 h_3))))
                            (Eq.refl true)))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEq
                          (Transcendence.Arith.Scl.Rules.L true
                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.L true (ClockSector.hi (Ix c)))
                            (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                          (Transcendence.Arith.Scl.Pack.atomM _p101)
                          (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p106)
                            (Transcendence.Arith.Scl.Pack.atomP _p100))
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (ClockSector.hi (Ix c))
                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2
                            ((Transcendence.Arith.Scl.Rules.mulAbs true (gap c)⁻¹
                                    (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p163)) _p169
                                (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (3 : ℕ) * ‖P‖)
                                        |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹|
                                        (Transcendence.Arith.Scl.Pack.atomM _p164)
                                        (Transcendence.Arith.Scl.Pack.atomP _p170)
                                        (Transcendence.Arith.Scl.Asym.realNLe
                                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                              gap c|
                                          (Params.M p ^ (3 : ℕ) * ‖P‖) h)))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofEq
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹)
                                          (Transcendence.Arith.Scl.RealTerm.add
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                          _p172 (Transcendence.Arith.Scl.Pack.addP _p173 _p174)
                                          (Transcendence.Arith.Scl.Monomial.Proof.dist (gap c)⁻¹
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹)
                                            (Transcendence.Arith.Scl.RealTerm.add
                                              ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                ((gap c)⁻¹ *
                                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.join
                                              ((gap c)⁻¹ *
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                (gap c)⁻¹)
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                ((gap c)⁻¹ * (1 : ℝ)))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge (gap c)⁻¹
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                ((gap c)⁻¹ * (1 : ℝ))
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  (1 : ℝ))
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  ((gap c)⁻¹ * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                  ((gap c)⁻¹ * (1 : ℝ)) (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.right ((gap c)⁻¹ * (1 : ℝ)))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                (gap c)⁻¹
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  (1 : ℝ))
                                                ((gap c)⁻¹ * (1 : ℝ))
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  ((gap c)⁻¹ * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                  (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ)) ((gap c)⁻¹ * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.left ((gap c)⁻¹ * (1 : ℝ))))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.add (gap c)⁻¹
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.neg (gap c)⁻¹
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                  ((gap c)⁻¹ *
                                                    (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                            (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofLE
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                          |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                                          (Transcendence.Arith.Scl.Pack.negM
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Pack.atomP _p165))
                                          _p175
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                                  ((gap c)⁻¹ *
                                                    (ClockSector.hi (Ix c) *
                                                      WithLp.ofLp P (0 : Fin (2 : ℕ))))).2.2.1))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (3 : ℕ) * ‖P‖|
                                        (Params.M p ^ (3 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p167) _p176
                                        ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                    (Params.M p ^ (3 : ℕ) * ‖P‖)).2.2.2.1
                                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ))
                                                        ‖P‖).2.2.2.2.1
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                                  (Eq.refl true)).1
                                              (Transcendence.Arith.Scl.RealTerm.weaken
                                                Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (1000 : ℝ) (Params.M p)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                        (1000 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                          false (nat_lit 1000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                    (Eq.refl true))
                                                  (M_large p))))
                                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                              |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                              (Transcendence.Arith.Scl.Rules.abs_rules true
                                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                              (hx (0 : Fin (2 : ℕ)))))))
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofEq
                                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹|
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹)
                                          _p177 _p178
                                          ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                        (gap c)⁻¹)).2.2.2.1
                                            h_1))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        |Params.M p ^ (3 : ℕ) * ‖P‖|
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p163))
                                        (Transcendence.Arith.Scl.Pack.atomP _p167)
                                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                                          (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (Params.M p) |Params.M p|
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (1000 : ℝ) (Params.M p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                      (1000 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                        false (nat_lit 1000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                  (Eq.refl true))
                                                (M_large p))
                                              (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                          h_2))
                                      (Transcendence.Arith.Scl.Pack.ofLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                        (Params.M p ^ (3 : ℕ) * ‖P‖)
                                        (Transcendence.Arith.Scl.Pack.scaleM
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))) (nat_lit 2) _p179)
                                        _p176 h_3))))
                                (Eq.refl true))))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p102)
                          (Transcendence.Arith.Scl.Pack.atomP _p132)
                          (Transcendence.Arith.Scl.liftLe true |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                            (hx (0 : Fin (2 : ℕ)))
                            ((Transcendence.Arith.Scl.Rules.mulAbs true (ClockSector.hi (Ix c))
                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                              ((Transcendence.Arith.Scl.Rules.mulAbs true (gap c)⁻¹
                                      (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p163)) _p169
                                  (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (3 : ℕ) * ‖P‖)
                                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹|
                                          (Transcendence.Arith.Scl.Pack.atomM _p164)
                                          (Transcendence.Arith.Scl.Pack.atomP _p170)
                                          (Transcendence.Arith.Scl.Asym.realNLe
                                            |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                                gap c|
                                            (Params.M p ^ (3 : ℕ) * ‖P‖) h)))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                          (Transcendence.Arith.Scl.Pack.ofEq
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹)
                                            (Transcendence.Arith.Scl.RealTerm.add
                                              ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                ((gap c)⁻¹ *
                                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                            _p172 (Transcendence.Arith.Scl.Pack.addP _p173 _p174)
                                            (Transcendence.Arith.Scl.Monomial.Proof.dist (gap c)⁻¹
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                (gap c)⁻¹)
                                              (Transcendence.Arith.Scl.RealTerm.add
                                                ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  ((gap c)⁻¹ *
                                                    (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.join
                                                ((gap c)⁻¹ *
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  (gap c)⁻¹)
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  ((gap c)⁻¹ * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.merge (gap c)⁻¹
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                  ((gap c)⁻¹ * (1 : ℝ))
                                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                    (1 : ℝ))
                                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                    ((gap c)⁻¹ * (1 : ℝ)))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                                  (Transcendence.Arith.Scl.Monomial.Proof.single
                                                    (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                                    (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                    ((gap c)⁻¹ * (1 : ℝ)) (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ))
                                                    (Transcendence.Arith.Scl.Monomial.Proof.right
                                                      ((gap c)⁻¹ * (1 : ℝ)))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.merge
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                  (gap c)⁻¹
                                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                    (1 : ℝ))
                                                  ((gap c)⁻¹ * (1 : ℝ))
                                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                    ((gap c)⁻¹ * (1 : ℝ)))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.single
                                                    (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                                  (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                                    (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                    (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ)) ((gap c)⁻¹ * (1 : ℝ))
                                                    (Transcendence.Arith.Scl.Monomial.Proof.left
                                                      ((gap c)⁻¹ * (1 : ℝ))))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.add (gap c)⁻¹
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                                (Transcendence.Arith.Scl.RealTerm.neg
                                                  ((gap c)⁻¹ *
                                                    (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                  ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.neg (gap c)⁻¹
                                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                  ((gap c)⁻¹ *
                                                    (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                    ((gap c)⁻¹ *
                                                      (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                              (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                          (Transcendence.Arith.Scl.Pack.ofLE
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                            |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                                            (Transcendence.Arith.Scl.Pack.negM
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              (Transcendence.Arith.Scl.Pack.atomP _p165))
                                            _p175
                                            (Transcendence.Arith.Scl.Rules.abs_rules true
                                                    ((gap c)⁻¹ *
                                                      (ClockSector.hi (Ix c) *
                                                        WithLp.ofLp P (0 : Fin (2 : ℕ))))).2.2.1))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (3 : ℕ) * ‖P‖|
                                          (Params.M p ^ (3 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p167) _p176
                                          ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                      (Params.M p ^ (3 : ℕ) * ‖P‖)).2.2.2.1
                                            ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ))
                                                          ‖P‖).2.2.2.2.1
                                              ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                                    (Eq.refl true)).1
                                                (Transcendence.Arith.Scl.RealTerm.weaken
                                                  Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    (1000 : ℝ) (Params.M p)
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                            Transcendence.Arith.Scl.Rules.one_rule))
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000)
                                                            (1 : ℝ))
                                                          (1000 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                            false (nat_lit 1000) (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                      (Eq.refl true))
                                                    (M_large p))))
                                              (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                                |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                                (Transcendence.Arith.Scl.Rules.abs_rules true
                                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                                (hx (0 : Fin (2 : ℕ)))))))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                          (Transcendence.Arith.Scl.Pack.ofEq
                                            |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                (gap c)⁻¹|
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹)
                                            _p177 _p178
                                            ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                          (gap c)⁻¹)).2.2.2.1
                                              h_1))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          |Params.M p ^ (3 : ℕ) * ‖P‖|
                                          (Transcendence.Arith.Scl.Pack.zeroM
                                            (Transcendence.Arith.Scl.Pack.envOf _p163))
                                          (Transcendence.Arith.Scl.Pack.atomP _p167)
                                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                                            (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (Params.M p) |Params.M p|
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (1000 : ℝ) (Params.M p)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                        (1000 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                          false (nat_lit 1000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                    (Eq.refl true))
                                                  (M_large p))
                                                (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                            h_2))
                                        (Transcendence.Arith.Scl.Pack.ofLT
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                          (Params.M p ^ (3 : ℕ) * ‖P‖)
                                          (Transcendence.Arith.Scl.Pack.scaleM
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))) (nat_lit 2) _p179)
                                          _p176 h_3))))
                                  (Eq.refl true))))))))))))
            (Eq.refl true))
    fun
      (h_1 :
        Transcendence.Arith.Scl.RealTerm.lt
          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) * (gap c)⁻¹)
          Transcendence.Arith.Scl.RealTerm.zero) ↦
    Transcendence.Arith.Scl.splitGuard |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
      (fun (h : Transcendence.Arith.Scl.RealTerm.le |‖P‖| Transcendence.Arith.Scl.RealTerm.zero) ↦
        Transcendence.Arith.Scl.Pack.finish
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.ofLE |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))|
              Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p2)
              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
              (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero
                |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))|
                (Transcendence.Arith.Scl.revLt
                  (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero
                    |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                  Transcendence.Arith.Scl.RealTerm.zero |WithLp.ofLp P (0 : Fin (2 : ℕ))|
                  (Transcendence.Arith.Scl.Rules.mulAbs true (ClockSector.hi (Ix c))
                        (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                  (Transcendence.Arith.Scl.chainWW |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                    Transcendence.Arith.Scl.RealTerm.zero (hx (0 : Fin (2 : ℕ)))
                    (Transcendence.Arith.Scl.chainWW ‖P‖ |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.1 h)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p1)) _p25
                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p7)) _p24 (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                      (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p7)) _p23
                      (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                        (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p181))
                        (Transcendence.Arith.Scl.Pack.atomM _p183) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE |WithLp.ofLp P (1 : Fin (2 : ℕ))|
                            Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p182)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p181))
                            (Transcendence.Arith.Scl.chainWW |WithLp.ofLp P (1 : Fin (2 : ℕ))| ‖P‖
                              Transcendence.Arith.Scl.RealTerm.zero (hx (1 : Fin (2 : ℕ)))
                              (Transcendence.Arith.Scl.chainWW ‖P‖ |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.1 h)))
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (1 : Fin (2 : ℕ))))
                            |WithLp.ofLp P (1 : Fin (2 : ℕ))|
                            (Transcendence.Arith.Scl.Pack.negM (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                              (Transcendence.Arith.Scl.Pack.atomP _p183))
                            (Transcendence.Arith.Scl.Pack.atomP _p182)
                            (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.2.1))
                        (Eq.refl true)))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT
                        (WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                        Transcendence.Arith.Scl.RealTerm.zero _p22
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p7))
                        (Transcendence.Arith.Scl.RealTerm.notLe Transcendence.Arith.Scl.RealTerm.zero
                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.revLe
                            (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                            Transcendence.Arith.Scl.RealTerm.zero
                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                              (gap c)⁻¹)
                            (Transcendence.Arith.Scl.skipGuard
                              (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                              (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero (gap c)⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                  (gap c)⁻¹))
                              (Transcendence.Arith.Scl.Rules.mul_rules true
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (gap c)⁻¹).2.2.2.2.1
                              (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (gap c)⁻¹
                                ((Transcendence.Arith.Scl.Rules.inv_rules true (gap c)).2.1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((1 : ℝ) * (Params.M p)⁻¹) (gap c)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (Params.M p)⁻¹ ((1 : ℝ) * (Params.M p)⁻¹)
                                      ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (1000 : ℝ) (Params.M p)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1000 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p15))
                                            (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                (1000 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                  (nat_lit 1000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                            (Eq.refl true))
                                          (M_large p)))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹)
                                          (Params.M p)⁻¹ false (nat_lit 1) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false
                                            (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))
                                    hg))))
                            h_1)))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.RealTerm.neg
                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                        (WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.addM (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.RealTerm.neg
                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                          _p12
                          (Transcendence.Arith.Scl.Pack.negM (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                            _p11))
                        _p13
                        (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                  (Eq.refl true)))
              (Transcendence.Arith.Scl.Pack.ofLE (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                |ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))| _p4 _p26
                (Transcendence.Arith.Scl.Rules.abs_rules true
                      (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1)))
          (Eq.refl true))
      fun (h_2 : Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero |‖P‖|) ↦
      Transcendence.Arith.Scl.splitGuard (Params.M p ^ (3 : ℕ) * ‖P‖)
        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
          (Transcendence.Arith.Scl.RealTerm.neg ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))
        (fun
            (h :
              Transcendence.Arith.Scl.RealTerm.le (Params.M p ^ (3 : ℕ) * ‖P‖)
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                  (Transcendence.Arith.Scl.RealTerm.neg ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))) ↦
          Transcendence.Arith.Scl.Pack.finish
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹))
                        (Transcendence.Arith.Scl.Rules.L true (gap c)) (Transcendence.Arith.Scl.Pack.atomM _p48)
                        (Transcendence.Arith.Scl.Pack.atomP _p49)
                        (Transcendence.Arith.Scl.liftLe true ((1 : ℝ) * (Params.M p)⁻¹) (gap c) hg
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)⁻¹
                            ((1 : ℝ) * (Params.M p)⁻¹)
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                        (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                  (Eq.refl true))
                                (M_large p)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                                false (nat_lit 1) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false (nat_lit 1)
                                  (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2421)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p44))
                        (Transcendence.Arith.Scl.Pack.atomP _p62) Transcendence.Arith.Scl.Rules.one_rule)))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2421)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p62) _p63
                        (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (1 : ℝ) false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹)
                        (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹))
                        (Transcendence.Arith.Scl.Pack.atomM _p47) (Transcendence.Arith.Scl.Pack.atomP _p48)
                        (Transcendence.Arith.Scl.Rules.compareEq true ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹ false
                            (nat_lit 1) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false (nat_lit 1)
                              (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (1 : Fin (2 : ℕ))))
                        (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (1 : Fin (2 : ℕ))|)
                        (Transcendence.Arith.Scl.Pack.atomM _p45) (Transcendence.Arith.Scl.Pack.atomP _p46)
                        (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.2.2.2.2))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹)
                        (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p64)
                        (Transcendence.Arith.Scl.Pack.atomP _p47)
                        (Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).1)))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                          (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p50))
                        (Transcendence.Arith.Scl.Pack.atomP _p58)
                        (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.2.1))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (gap c)))
                          (Transcendence.Arith.Scl.Pack.atomM _p51) (Transcendence.Arith.Scl.Pack.atomM _p49)
                          (Transcendence.Arith.Scl.Rules.inv_rules true (gap c)).1))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                          (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p55)
                          (Transcendence.Arith.Scl.Pack.atomP _p56)
                          (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.atomM _p54))
                          (Transcendence.Arith.Scl.Pack.atomM _p53))
                        (Transcendence.Arith.Scl.Pack.atomP _p55)
                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                          (nat_lit 125) (Eq.refl true) (Eq.refl true))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p65
                        (Transcendence.Arith.Scl.Pack.atomP _p54) (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.atomM _p52))
                        (Transcendence.Arith.Scl.Pack.atomP _p53)
                        (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                          (Eq.refl true))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (nat_lit 594) _p65)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p52))
                        (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                            (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p56)
                        _p64
                        (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                            (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                  (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p17))
                                (Transcendence.Arith.Scl.Pack.atomP _p16)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                            (Eq.refl true)))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p58)
                          (Transcendence.Arith.Scl.Pack.atomM _p57))
                        (Transcendence.Arith.Scl.Pack.atomP _p60)
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                            (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                |Params.M p|
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p))
                                (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                            h_2)))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                      (Transcendence.Arith.Scl.Pack.ofEq
                        (Transcendence.Arith.Scl.Rules.L true ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                        (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹)
                          (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (1 : Fin (2 : ℕ)))))
                        (Transcendence.Arith.Scl.Pack.atomM _p61)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p51)
                          (Transcendence.Arith.Scl.Pack.atomP _p45))
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (gap c)⁻¹
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.2.2.2.2.2.2.2.2.2.2
                          (Transcendence.Arith.Scl.Pack.concludeLT ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                            Transcendence.Arith.Scl.RealTerm.zero _p76
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67)) (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (Params.M p ^ (3 : ℕ) * ‖P‖)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                                (Transcendence.Arith.Scl.Pack.atomP _p68)
                                ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).1
                                  ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                      (Params.M p)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                        (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p15))
                                              (Transcendence.Arith.Scl.Pack.atomP _p17)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p17))
                                            (Transcendence.Arith.Scl.Pack.atomP _p16)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                              (nat_lit 1000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                        (Eq.refl true))
                                      (M_large p)))
                                  (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                                    (Transcendence.Arith.Scl.revEq
                                      (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                                      |‖P‖| (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                      (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                        (Transcendence.Arith.Scl.RealTerm.neg ‖P‖) |‖P‖|
                                        (Transcendence.Arith.Scl.Pack.atomM _p73)
                                        (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p72))
                                            (Transcendence.Arith.Scl.Pack.atomP _p73)
                                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                              |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                              (Transcendence.Arith.Scl.Rules.abs_rules true
                                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                              (hx (0 : Fin (2 : ℕ)))))
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p72))
                                            (Transcendence.Arith.Scl.Pack.atomP _p74) h_2))
                                        (Eq.refl true))))))
                              (Transcendence.Arith.Scl.Pack.ofLE (Params.M p ^ (3 : ℕ) * ‖P‖)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                  (Transcendence.Arith.Scl.RealTerm.neg ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))
                                _p75 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p70) h))
                            (Eq.refl true)))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.L true ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                          (Transcendence.Arith.Scl.Pack.atomM _p60)
                          (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p61)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p63))
                          (Transcendence.Arith.Scl.Rules.compareLe true false true (nat_lit 0) (nat_lit 1)
                            (Params.M p ^ (3 : ℕ) * ‖P‖) ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                            ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).1
                              ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p)))
                              (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.revEq
                                  (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero) |‖P‖|
                                  (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                  (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                  (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                    |‖P‖| (Transcendence.Arith.Scl.Pack.atomM _p73)
                                    (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72))
                                        (Transcendence.Arith.Scl.Pack.atomP _p73)
                                        (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                          (hx (0 : Fin (2 : ℕ)))))
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72))
                                        (Transcendence.Arith.Scl.Pack.atomP _p74) h_2))
                                    (Eq.refl true)))))
                            h)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (1 : Fin (2 : ℕ))|)
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p46)
                          (Transcendence.Arith.Scl.Pack.atomP _p57)
                          (Transcendence.Arith.Scl.liftLe true |WithLp.ofLp P (1 : Fin (2 : ℕ))| ‖P‖
                            (hx (1 : Fin (2 : ℕ)))
                            ((Transcendence.Arith.Scl.Rules.mulAbs true (gap c)⁻¹ (WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                |(gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))|
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p185))
                                (Transcendence.Arith.Scl.Pack.atomM _p187) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                    Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p186)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p185))
                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                      ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      Transcendence.Arith.Scl.RealTerm.zero _p76
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                                      (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          (Params.M p ^ (3 : ℕ) * ‖P‖)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                                          (Transcendence.Arith.Scl.Pack.atomP _p68)
                                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).1
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                                    (Eq.refl true)).2.1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (1000 : ℝ) (Params.M p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                      (1000 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                        false (nat_lit 1000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                  (Eq.refl true))
                                                (M_large p)))
                                            (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖
                                              Transcendence.Arith.Scl.RealTerm.zero
                                              (Transcendence.Arith.Scl.revEq
                                                (Transcendence.Arith.Scl.RealTerm.le ‖P‖
                                                  Transcendence.Arith.Scl.RealTerm.zero)
                                                |‖P‖| (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                                (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  (Transcendence.Arith.Scl.RealTerm.neg ‖P‖) |‖P‖|
                                                  (Transcendence.Arith.Scl.Pack.atomM _p73)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                      Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p72))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p73)
                                                      (Transcendence.Arith.Scl.chainWW
                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                        |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                                        (Transcendence.Arith.Scl.Rules.abs_rules true
                                                            (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                                        (hx (0 : Fin (2 : ℕ)))))
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p72))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p74) h_2))
                                                  (Eq.refl true))))))
                                        (Transcendence.Arith.Scl.Pack.ofLE (Params.M p ^ (3 : ℕ) * ‖P‖)
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))
                                          _p75 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p70) h))
                                      (Eq.refl true)))
                                  (Transcendence.Arith.Scl.Pack.ofLE
                                    (Transcendence.Arith.Scl.RealTerm.neg ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                    |(gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))|
                                    (Transcendence.Arith.Scl.Pack.negM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      (Transcendence.Arith.Scl.Pack.atomP _p186))
                                    (Transcendence.Arith.Scl.Pack.atomP _p187)
                                    (Transcendence.Arith.Scl.Rules.abs_rules true
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))).2.2.1))
                                (Eq.refl true)))))))))))
            (Eq.refl true))
        fun
          (h_3 :
            Transcendence.Arith.Scl.RealTerm.lt
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                (Transcendence.Arith.Scl.RealTerm.neg ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))
              (Params.M p ^ (3 : ℕ) * ‖P‖)) ↦
        Transcendence.Arith.Scl.Pack.finish
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true |ClockSector.hi (Ix c)|)
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p107)
                      _p109
                      (Transcendence.Arith.Scl.Rules.weak_le true |ClockSector.hi (Ix c)| (Params.M p) ha
                        (Transcendence.Arith.Scl.Rules.abs_rules true (ClockSector.hi (Ix c))).1
                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                              (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p112))
                                (Transcendence.Arith.Scl.Pack.atomM _p115) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p112))
                                      (Transcendence.Arith.Scl.Pack.atomP _p114)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                          Transcendence.Arith.Scl.Rules.one_rule
                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                              (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                          (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p112))
                                      (Transcendence.Arith.Scl.Pack.atomP _p113)
                                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                          (Transcendence.Arith.Scl.Pack.zeroP
                                            (Transcendence.Arith.Scl.Pack.envOf _p117))
                                          (Transcendence.Arith.Scl.Pack.atomM _p119) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p117))
                                                (Transcendence.Arith.Scl.Pack.atomP _p118)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p121))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p122) (nat_lit 255)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 593)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p121))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p123)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                          Transcendence.Arith.Scl.Rules.one_rule
                                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                              false (nat_lit 1) (nat_lit 0)
                                                              Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                          (nat_lit 1)))
                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p123))
                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                        (Transcendence.Arith.Scl.Pack.atomP _p122))
                                                      (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5)
                                                          (nat_lit 256) (nat_lit 594) (nat_lit 595) (Eq.refl true)
                                                          (Eq.refl true)).1))
                                                  (Eq.refl true))))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p118))
                                              (Transcendence.Arith.Scl.Pack.atomP _p119)
                                              (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3)
                                                (nat_lit 5) (Eq.refl true))))
                                          (Eq.refl true))))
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
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                          (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p114))
                                        (Transcendence.Arith.Scl.Pack.atomM _p113))
                                      (Transcendence.Arith.Scl.Pack.atomP _p115)
                                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3)
                                        (nat_lit 2) (nat_lit 125) (Eq.refl true) (Eq.refl true)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000)
                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                            (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                      (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p17))
                                    (Transcendence.Arith.Scl.Pack.atomP _p16)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                (Eq.refl true))))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2293)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p99))
                      (Transcendence.Arith.Scl.Pack.atomP _p137) Transcendence.Arith.Scl.Rules.one_rule)))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2293)
                    (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p137) _p138
                      (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                        false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.L true (ClockSector.hi (Ix c)))
                        (Transcendence.Arith.Scl.Rules.L true |ClockSector.hi (Ix c)|)
                        (Transcendence.Arith.Scl.Pack.atomM _p106) (Transcendence.Arith.Scl.Pack.atomP _p107)
                        (Transcendence.Arith.Scl.Rules.abs_rules true (ClockSector.hi (Ix c))).2.2.2.2.2))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹)
                        (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹))
                        (Transcendence.Arith.Scl.Pack.atomM _p103) (Transcendence.Arith.Scl.Pack.atomP _p105)
                        (Transcendence.Arith.Scl.Rules.compareEq true ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹ false
                            (nat_lit 1) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false (nat_lit 1)
                              (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                      (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                      (Transcendence.Arith.Scl.Pack.atomM _p100) (Transcendence.Arith.Scl.Pack.atomP _p102)
                      (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2.2.2))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEq
                        (Transcendence.Arith.Scl.Rules.L true
                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                              (gap c)⁻¹|)
                        (Transcendence.Arith.Scl.Rules.L true
                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                            (gap c)⁻¹))
                        (Transcendence.Arith.Scl.Pack.atomM _p124) (Transcendence.Arith.Scl.Pack.atomP _p128)
                        (Transcendence.Arith.Scl.Rules.abs_rules true
                                    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹)).2.2.2.2.2))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)⁻¹)
                        (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p109)
                        (Transcendence.Arith.Scl.Pack.atomP _p103)
                        (Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).1))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                      (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                        (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p108))
                      (Transcendence.Arith.Scl.Pack.atomP _p133)
                      (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.2.1))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹)
                        (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (gap c)))
                        (Transcendence.Arith.Scl.Pack.atomM _p125) (Transcendence.Arith.Scl.Pack.atomM _p104)
                        (Transcendence.Arith.Scl.Rules.inv_rules true (gap c)).1))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                        (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p130)
                        (Transcendence.Arith.Scl.Pack.atomP _p131)
                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.atomM _p129))
                        (Transcendence.Arith.Scl.Pack.atomM _p127))
                      (Transcendence.Arith.Scl.Pack.atomP _p130)
                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                        (nat_lit 125) (Eq.refl true) (Eq.refl true))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p139
                        (Transcendence.Arith.Scl.Pack.atomP _p129) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.atomM _p126))
                        (Transcendence.Arith.Scl.Pack.atomP _p127)
                        (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                          (Eq.refl true))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                    (Transcendence.Arith.Scl.Pack.ofLE
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                        _p139)
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p126))
                      (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                          (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p131)
                        _p109
                        (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                            (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                  (Transcendence.Arith.Scl.Pack.atomP _p17) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p17))
                                (Transcendence.Arith.Scl.Pack.atomP _p16)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                            (Eq.refl true)))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (Params.M p)⁻¹))
                        (Transcendence.Arith.Scl.Rules.L true (gap c)) (Transcendence.Arith.Scl.Pack.atomM _p105)
                        (Transcendence.Arith.Scl.Pack.atomP _p104)
                        (Transcendence.Arith.Scl.liftLe true ((1 : ℝ) * (Params.M p)⁻¹) (gap c) hg
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)⁻¹
                            ((1 : ℝ) * (Params.M p)⁻¹)
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.M p)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                        (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                  (Eq.refl true))
                                (M_large p)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (Params.M p)⁻¹) (Params.M p)⁻¹
                                false (nat_lit 1) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (Params.M p)⁻¹ false (nat_lit 1)
                                  (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                        (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                      (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                        (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p133)
                        (Transcendence.Arith.Scl.Pack.atomM _p132))
                      (Transcendence.Arith.Scl.Pack.atomP _p136)
                      ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                          (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                              |Params.M p|
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                        (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                  (Eq.refl true))
                                (M_large p))
                              (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                          h_2))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLT
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Rules.L true
                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                              (gap c)⁻¹|)
                        (Transcendence.Arith.Scl.Pack.atomM _p136) (Transcendence.Arith.Scl.Pack.atomP _p124)
                        (Transcendence.Arith.Scl.liftLt true (Params.M p ^ (3 : ℕ) * ‖P‖)
                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                              (gap c)⁻¹|
                          (Transcendence.Arith.Scl.Asym.realNLe
                            |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                gap c|
                            (Params.M p ^ (3 : ℕ) * ‖P‖) h)
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).1
                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p15))
                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                        (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                  (Eq.refl true))
                                (M_large p)))
                            (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.revEq
                                (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero) |‖P‖|
                                (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                  |‖P‖| (Transcendence.Arith.Scl.Pack.atomM _p73)
                                  (Transcendence.Arith.Scl.Pack.atomM _p74) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72))
                                      (Transcendence.Arith.Scl.Pack.atomP _p73)
                                      (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                        (Transcendence.Arith.Scl.Rules.abs_rules true
                                            (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                        (hx (0 : Fin (2 : ℕ)))))
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72))
                                      (Transcendence.Arith.Scl.Pack.atomP _p74) h_2))
                                  (Eq.refl true))))))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true
                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                            (gap c)⁻¹))
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true
                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                        (Transcendence.Arith.Scl.Pack.atomM _p128)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p135)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p138))
                        (Transcendence.Arith.Scl.Rules.compareLe true true false (nat_lit 0) (nat_lit 1)
                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) - ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                            (gap c)⁻¹)
                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.RealTerm.neg
                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p188))
                            (Transcendence.Arith.Scl.Pack.negM
                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹)
                              (Transcendence.Arith.Scl.Pack.atomP _p189))
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.ofLT
                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹)
                              Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p189)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p188)) h_1)
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Pack.concludeLE
                            (Transcendence.Arith.Scl.RealTerm.neg
                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                (gap c)⁻¹))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                            _p151
                            (Transcendence.Arith.Scl.Pack.scaleM
                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))) (nat_lit 2) _p153)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (3 : ℕ) * ‖P‖)
                                  |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹|
                                  (Transcendence.Arith.Scl.Pack.atomM _p145) (Transcendence.Arith.Scl.Pack.atomP _p148)
                                  (Transcendence.Arith.Scl.Asym.realNLe
                                    |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                        gap c|
                                    (Params.M p ^ (3 : ℕ) * ‖P‖) h))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.add ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      (Transcendence.Arith.Scl.RealTerm.neg
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹)
                                    (Transcendence.Arith.Scl.Pack.addM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      (Transcendence.Arith.Scl.RealTerm.neg
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                      _p155
                                      (Transcendence.Arith.Scl.Pack.negM
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        (Transcendence.Arith.Scl.Pack.atomP _p146)))
                                    _p150
                                    (Transcendence.Arith.Scl.Monomial.Proof.dist (gap c)⁻¹
                                      (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                      (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹)
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.join
                                        ((gap c)⁻¹ *
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹)
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          ((gap c)⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.merge (gap c)⁻¹
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          ((gap c)⁻¹ * (1 : ℝ))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (1 : ℝ))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            ((gap c)⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                          (Transcendence.Arith.Scl.Monomial.Proof.single
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            ((gap c)⁻¹ * (1 : ℝ)) (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Monomial.Proof.right ((gap c)⁻¹ * (1 : ℝ)))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.merge
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (gap c)⁻¹
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (1 : ℝ))
                                          ((gap c)⁻¹ * (1 : ℝ))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            ((gap c)⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.single
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                          (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ)) ((gap c)⁻¹ * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Monomial.Proof.left ((gap c)⁻¹ * (1 : ℝ))))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.add (gap c)⁻¹
                                        (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.neg (gap c)⁻¹
                                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                      (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofEq
                                  |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹|
                                  (Transcendence.Arith.Scl.RealTerm.neg
                                    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹))
                                  _p154 _p151
                                  ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  (gap c)⁻¹)).2.2.2.2.1
                                    (Transcendence.Arith.Scl.RealTerm.weaken
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹)
                                      Transcendence.Arith.Scl.RealTerm.zero h_1)))
                                (Transcendence.Arith.Scl.Pack.ofLT
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                    (Transcendence.Arith.Scl.RealTerm.neg
                                      ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))
                                  (Params.M p ^ (3 : ℕ) * ‖P‖)
                                  (Transcendence.Arith.Scl.Pack.scaleM
                                    (Transcendence.Arith.Scl.RealTerm.neg ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                    (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.negM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      _p152))
                                  _p156 h_3)))
                            (Eq.refl true)))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (gap c)⁻¹)
                        (Transcendence.Arith.Scl.Rules.L true
                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                      (Transcendence.Arith.Scl.Pack.atomM _p135)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p125)
                        (Transcendence.Arith.Scl.Pack.atomP _p101))
                      ((Transcendence.Arith.Scl.Rules.mulAbs true (gap c)⁻¹
                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p163)) _p169
                          (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (3 : ℕ) * ‖P‖)
                                  |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹|
                                  (Transcendence.Arith.Scl.Pack.atomM _p164) (Transcendence.Arith.Scl.Pack.atomP _p170)
                                  (Transcendence.Arith.Scl.Asym.realNLe
                                    |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                        gap c|
                                    (Params.M p ^ (3 : ℕ) * ‖P‖) h)))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.add ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      (Transcendence.Arith.Scl.RealTerm.neg
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                    ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                      (gap c)⁻¹)
                                    (Transcendence.Arith.Scl.Pack.addM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      (Transcendence.Arith.Scl.RealTerm.neg
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                      _p179
                                      (Transcendence.Arith.Scl.Pack.negM
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        (Transcendence.Arith.Scl.Pack.atomP _p165)))
                                    _p178
                                    (Transcendence.Arith.Scl.Monomial.Proof.dist (gap c)⁻¹
                                      (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                        ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                      (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹)
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.join
                                        ((gap c)⁻¹ *
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹)
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          ((gap c)⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.merge (gap c)⁻¹
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          ((gap c)⁻¹ * (1 : ℝ))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (1 : ℝ))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            ((gap c)⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                          (Transcendence.Arith.Scl.Monomial.Proof.single
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            ((gap c)⁻¹ * (1 : ℝ)) (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Monomial.Proof.right ((gap c)⁻¹ * (1 : ℝ)))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.merge
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (gap c)⁻¹
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (1 : ℝ))
                                          ((gap c)⁻¹ * (1 : ℝ))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            ((gap c)⁻¹ * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.single
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                          (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ)) ((gap c)⁻¹ * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Monomial.Proof.left ((gap c)⁻¹ * (1 : ℝ))))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.add (gap c)⁻¹
                                        (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.neg (gap c)⁻¹
                                          (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                      (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                        (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLE
                                    ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                    |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))| _p174 _p175
                                    (Transcendence.Arith.Scl.Rules.abs_rules true
                                          ((gap c)⁻¹ *
                                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))).2.1))))
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (3 : ℕ) * ‖P‖|
                                  (Params.M p ^ (3 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p167) _p176
                                  ((Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p ^ (3 : ℕ) * ‖P‖)).2.2.2.1
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2.2.1
                                      ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                            (Eq.refl true)).1
                                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                          (Params.M p)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (1000 : ℝ) (Params.M p)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p15))
                                              (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                  (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                    (nat_lit 1000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                              (Eq.refl true))
                                            (M_large p))))
                                      (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                        (Transcendence.Arith.Scl.Rules.abs_rules true
                                            (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                        (hx (0 : Fin (2 : ℕ)))))))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofEq
                                    |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹|
                                    (Transcendence.Arith.Scl.RealTerm.neg
                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                        (gap c)⁻¹))
                                    _p177 _p172
                                    ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                  ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                      ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                    (gap c)⁻¹)).2.2.2.2.1
                                      (Transcendence.Arith.Scl.RealTerm.weaken
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹)
                                        Transcendence.Arith.Scl.RealTerm.zero h_1)))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  |Params.M p ^ (3 : ℕ) * ‖P‖|
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p163))
                                  (Transcendence.Arith.Scl.Pack.atomP _p167)
                                  ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                                    (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (Params.M p) |Params.M p|
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (1000 : ℝ) (Params.M p)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1000 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p15))
                                            (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                (1000 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                  (nat_lit 1000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                            (Eq.refl true))
                                          (M_large p))
                                        (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                    h_2))
                                (Transcendence.Arith.Scl.Pack.ofLT
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                    (Transcendence.Arith.Scl.RealTerm.neg
                                      ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))
                                  (Params.M p ^ (3 : ℕ) * ‖P‖)
                                  (Transcendence.Arith.Scl.Pack.scaleM
                                    (Transcendence.Arith.Scl.RealTerm.neg ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                    (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.negM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                      _p173))
                                  _p176 h_3))))
                          (Eq.refl true)))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEq
                        (Transcendence.Arith.Scl.Rules.L true (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (ClockSector.hi (Ix c)))
                          (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                        (Transcendence.Arith.Scl.Pack.atomM _p101)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p106)
                          (Transcendence.Arith.Scl.Pack.atomP _p100))
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (ClockSector.hi (Ix c))
                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (gap c)⁻¹
                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p163)) _p169
                              (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (3 : ℕ) * ‖P‖)
                                      |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹|
                                      (Transcendence.Arith.Scl.Pack.atomM _p164)
                                      (Transcendence.Arith.Scl.Pack.atomP _p170)
                                      (Transcendence.Arith.Scl.Asym.realNLe
                                        |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                            gap c|
                                        (Params.M p ^ (3 : ℕ) * ‖P‖) h)))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.add
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                          (gap c)⁻¹)
                                        (Transcendence.Arith.Scl.Pack.addM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                          _p179
                                          (Transcendence.Arith.Scl.Pack.negM
                                            ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Pack.atomP _p165)))
                                        _p178
                                        (Transcendence.Arith.Scl.Monomial.Proof.dist (gap c)⁻¹
                                          (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹)
                                          (Transcendence.Arith.Scl.RealTerm.add
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.join
                                            ((gap c)⁻¹ *
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹)
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              ((gap c)⁻¹ * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.merge (gap c)⁻¹
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                              ((gap c)⁻¹ * (1 : ℝ))
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                (1 : ℝ))
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                ((gap c)⁻¹ * (1 : ℝ)))
                                              (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                              (Transcendence.Arith.Scl.Monomial.Proof.single
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                ((gap c)⁻¹ * (1 : ℝ)) (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ))
                                                (Transcendence.Arith.Scl.Monomial.Proof.right ((gap c)⁻¹ * (1 : ℝ)))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.merge
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                              (gap c)⁻¹
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                (1 : ℝ))
                                              ((gap c)⁻¹ * (1 : ℝ))
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                ((gap c)⁻¹ * (1 : ℝ)))
                                              (Transcendence.Arith.Scl.Monomial.Proof.single
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                              (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ)) ((gap c)⁻¹ * (1 : ℝ))
                                                (Transcendence.Arith.Scl.Monomial.Proof.left ((gap c)⁻¹ * (1 : ℝ))))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.add (gap c)⁻¹
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                              ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.neg (gap c)⁻¹
                                              (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                ((gap c)⁻¹ *
                                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                          (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                            (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLE
                                        ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))| _p174
                                        _p175
                                        (Transcendence.Arith.Scl.Rules.abs_rules true
                                              ((gap c)⁻¹ *
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))).2.1))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (3 : ℕ) * ‖P‖|
                                      (Params.M p ^ (3 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p167) _p176
                                      ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                  (Params.M p ^ (3 : ℕ) * ‖P‖)).2.2.2.1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ))
                                                      ‖P‖).2.2.2.2.1
                                          ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                                (Eq.refl true)).1
                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                              Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (1000 : ℝ) (Params.M p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                      (1000 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                        false (nat_lit 1000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                  (Eq.refl true))
                                                (M_large p))))
                                          (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                            |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                            (Transcendence.Arith.Scl.Rules.abs_rules true
                                                (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                            (hx (0 : Fin (2 : ℕ)))))))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofEq
                                        |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹|
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹))
                                        _p177 _p172
                                        ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                      ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                          ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                        (gap c)⁻¹)).2.2.2.2.1
                                          (Transcendence.Arith.Scl.RealTerm.weaken
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹)
                                            Transcendence.Arith.Scl.RealTerm.zero h_1)))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      |Params.M p ^ (3 : ℕ) * ‖P‖|
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p163))
                                      (Transcendence.Arith.Scl.Pack.atomP _p167)
                                      ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                                        (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (Params.M p) |Params.M p|
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (1000 : ℝ) (Params.M p)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                    (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                      (nat_lit 1000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                (Eq.refl true))
                                              (M_large p))
                                            (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                        h_2))
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))
                                      (Params.M p ^ (3 : ℕ) * ‖P‖)
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                        (nat_lit 2)
                                        (Transcendence.Arith.Scl.Pack.negM ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                          _p173))
                                      _p176 h_3))))
                              (Eq.refl true))))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                        (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p102)
                        (Transcendence.Arith.Scl.Pack.atomP _p132)
                        (Transcendence.Arith.Scl.liftLe true |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                          (hx (0 : Fin (2 : ℕ)))
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (ClockSector.hi (Ix c))
                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                            ((Transcendence.Arith.Scl.Rules.mulAbs true (gap c)⁻¹
                                    (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))|
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p163)) _p169
                                (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (3 : ℕ) * ‖P‖)
                                        |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹|
                                        (Transcendence.Arith.Scl.Pack.atomM _p164)
                                        (Transcendence.Arith.Scl.Pack.atomP _p170)
                                        (Transcendence.Arith.Scl.Asym.realNLe
                                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) /
                                              gap c|
                                          (Params.M p ^ (3 : ℕ) * ‖P‖) h)))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.add
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                          ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                            (gap c)⁻¹)
                                          (Transcendence.Arith.Scl.Pack.addM
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                            _p179
                                            (Transcendence.Arith.Scl.Pack.negM
                                              ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              (Transcendence.Arith.Scl.Pack.atomP _p165)))
                                          _p178
                                          (Transcendence.Arith.Scl.Monomial.Proof.dist (gap c)⁻¹
                                            (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                              ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹)
                                            (Transcendence.Arith.Scl.RealTerm.add
                                              ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                ((gap c)⁻¹ *
                                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.join
                                              ((gap c)⁻¹ *
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                (gap c)⁻¹)
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                ((gap c)⁻¹ * (1 : ℝ)))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge (gap c)⁻¹
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                ((gap c)⁻¹ * (1 : ℝ))
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  (1 : ℝ))
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  ((gap c)⁻¹ * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                  ((gap c)⁻¹ * (1 : ℝ)) (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.right ((gap c)⁻¹ * (1 : ℝ)))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge
                                                (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                (gap c)⁻¹
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  (1 : ℝ))
                                                ((gap c)⁻¹ * (1 : ℝ))
                                                ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                  ((gap c)⁻¹ * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (gap c)⁻¹)
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                                  (WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                    ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                  (1 : ℝ) ((gap c)⁻¹ * (1 : ℝ)) ((gap c)⁻¹ * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.left ((gap c)⁻¹ * (1 : ℝ))))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.add (gap c)⁻¹
                                              (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                              ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (Transcendence.Arith.Scl.RealTerm.neg
                                                ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.neg (gap c)⁻¹
                                                (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                                ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                                (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                  ((gap c)⁻¹ *
                                                    (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                            (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (1 : Fin (2 : ℕ)))
                                              (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))))))
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofLE
                                          ((gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                          |(gap c)⁻¹ * (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ)))| _p174
                                          _p175
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                                ((gap c)⁻¹ *
                                                  (ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))))).2.1))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (3 : ℕ) * ‖P‖|
                                        (Params.M p ^ (3 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p167) _p176
                                        ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                    (Params.M p ^ (3 : ℕ) * ‖P‖)).2.2.2.1
                                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ))
                                                        ‖P‖).2.2.2.2.1
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ)
                                                  (Eq.refl true)).1
                                              (Transcendence.Arith.Scl.RealTerm.weaken
                                                Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (1000 : ℝ) (Params.M p)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                        (1000 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                          false (nat_lit 1000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                    (Eq.refl true))
                                                  (M_large p))))
                                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                              |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                              (Transcendence.Arith.Scl.Rules.abs_rules true
                                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                              (hx (0 : Fin (2 : ℕ)))))))
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofEq
                                          |(WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹|
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                              (gap c)⁻¹))
                                          _p177 _p172
                                          ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                        ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                            ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                          (gap c)⁻¹)).2.2.2.2.1
                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                              ((WithLp.ofLp P (1 : Fin (2 : ℕ)) -
                                                  ClockSector.hi (Ix c) * WithLp.ofLp P (0 : Fin (2 : ℕ))) *
                                                (gap c)⁻¹)
                                              Transcendence.Arith.Scl.RealTerm.zero h_1)))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        |Params.M p ^ (3 : ℕ) * ‖P‖|
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p163))
                                        (Transcendence.Arith.Scl.Pack.atomP _p167)
                                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                                          (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (Params.M p) |Params.M p|
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (1000 : ℝ) (Params.M p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p15))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                      (1000 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p16)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                        false (nat_lit 1000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                  (Eq.refl true))
                                                (M_large p))
                                              (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                          h_2))
                                      (Transcendence.Arith.Scl.Pack.ofLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ)))))
                                        (Params.M p ^ (3 : ℕ) * ‖P‖)
                                        (Transcendence.Arith.Scl.Pack.scaleM
                                          (Transcendence.Arith.Scl.RealTerm.neg
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))))
                                          (nat_lit 2)
                                          (Transcendence.Arith.Scl.Pack.negM
                                            ((gap c)⁻¹ * WithLp.ofLp P (1 : Fin (2 : ℕ))) _p173))
                                        _p176 h_3))))
                                (Eq.refl true))))))))))))
          (Eq.refl true)
)

lemma abs_lag_le {t : ℝ} (ht : |t| ≤ 2) (P : Plane) :
    |c.lag t P| ≤ p.M ^ 4 * ‖P‖ := by
  have hx : |P 0| ≤ ‖P‖ := PiLp.norm_apply_le P 0
  exact (
Classical.byContradiction fun (h : ¬|WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P| ≤ Params.M p ^ (4 : ℕ) * ‖P‖) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (t * ell c P) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons |t * ell c P| _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.full _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (1000 : ℝ) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.full _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.tail _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.tail _p2;
  let _p8 := Transcendence.Arith.Scl.Pack.atomM _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (t * ell c P) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ))) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.full _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.atomP _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.atomM _p13;
  let _p17 := Transcendence.Arith.Scl.Pack.atomP _p12;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.full _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.atomM _p12;
  let _p23 := Transcendence.Arith.Scl.Pack.atomP _p13;
  let _p24 := Transcendence.Arith.Scl.Pack.atomM _p14;
  let _p25 := Transcendence.Arith.Scl.Pack.atomP _p7;
  let _p26 := Transcendence.Arith.Scl.Pack.atomP _p2;
  let _p27 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 31664));
  let _p28 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖)) _p27;
  let _p29 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ))) _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) _p31;
  let _p33 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      _p32;
  let _p34 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
      _p33;
  let _p35 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p34;
  let _p36 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
      _p35;
  let _p37 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p36;
  let _p38 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖P‖) _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.full _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.tail _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.atomM _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.atomP _p49;
  let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons ‖P‖ (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons |‖P‖| _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.full _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p60 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p ^ (4 : ℕ) * ‖P‖) _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.full _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.tail _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.atomM _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.atomM _p61;
  let _p65 := Transcendence.Arith.Scl.Pack.atomP _p62;
  let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 43952));
  let _p67 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖)) _p66;
  let _p68 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ))) _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p68;
  let _p70 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|) _p69;
  let _p71 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)) _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (t * ell c P)) _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true |t|) _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true t) _p75;
  let _p77 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      _p76;
  let _p78 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p77;
  let _p79 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p78;
  let _p80 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true |ell c P|) _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (ell c P)) _p81;
  let _p83 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖)) _p82;
  let _p84 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ))) _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖P‖) _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.full _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.tail _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.tail _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.tail _p88;
  let _p90 := Transcendence.Arith.Scl.Pack.tail _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.tail _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.tail _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.tail _p92;
  let _p94 := Transcendence.Arith.Scl.Pack.tail _p93;
  let _p95 := Transcendence.Arith.Scl.Pack.tail _p94;
  let _p96 := Transcendence.Arith.Scl.Pack.tail _p95;
  let _p97 := Transcendence.Arith.Scl.Pack.tail _p96;
  let _p98 := Transcendence.Arith.Scl.Pack.tail _p97;
  let _p99 := Transcendence.Arith.Scl.Pack.tail _p98;
  let _p100 := Transcendence.Arith.Scl.Pack.tail _p99;
  let _p101 := Transcendence.Arith.Scl.Pack.tail _p100;
  let _p102 := Transcendence.Arith.Scl.Pack.tail _p101;
  let _p103 := Transcendence.Arith.Scl.Pack.atomM _p102;
  let _p104 := Transcendence.Arith.Scl.Pack.tail _p102;
  let _p105 := Transcendence.Arith.Scl.Pack.tail _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.tail _p105;
  let _p107 := Transcendence.Arith.Scl.Pack.atomP _p102;
  let _p108 := Transcendence.Arith.Scl.Pack.atomP _p99;
  let _p109 :=
    Transcendence.Arith.Scl.Pack.Slots.cons |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 32));
  let _p110 := Transcendence.Arith.Scl.Pack.Slots.cons (t * ell c P) _p109;
  let _p111 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ))) _p110;
  let _p112 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p ^ (4 : ℕ) * ‖P‖) _p111;
  let _p113 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) _p112;
  let _p114 := Transcendence.Arith.Scl.Pack.full _p113;
  let _p115 := Transcendence.Arith.Scl.Pack.atomP _p114;
  let _p116 := Transcendence.Arith.Scl.Pack.tail _p114;
  let _p117 := Transcendence.Arith.Scl.Pack.tail _p116;
  let _p118 := Transcendence.Arith.Scl.Pack.tail _p117;
  let _p119 := Transcendence.Arith.Scl.Pack.tail _p118;
  let _p120 := Transcendence.Arith.Scl.Pack.atomM _p114;
  let _p121 := Transcendence.Arith.Scl.Pack.atomP _p117;
  let _p122 := Transcendence.Arith.Scl.Pack.atomM _p118;
  let _p123 := Transcendence.Arith.Scl.Pack.atomM _p119;
  let _p124 := Transcendence.Arith.Scl.Pack.atomM _p117;
  let _p125 := Transcendence.Arith.Scl.Pack.atomP _p116;
  let _p126 :=
    Transcendence.Arith.Scl.Pack.Slots.cons |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 52));
  let _p127 := Transcendence.Arith.Scl.Pack.Slots.cons (t * ell c P) _p126;
  let _p128 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ))) _p127;
  let _p129 := Transcendence.Arith.Scl.Pack.Slots.cons |t * ell c P| _p128;
  let _p130 := Transcendence.Arith.Scl.Pack.Slots.cons |Params.M p ^ (4 : ℕ) * ‖P‖| _p129;
  let _p131 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p ^ (4 : ℕ) * ‖P‖) _p130;
  let _p132 := Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) _p131;
  let _p133 := Transcendence.Arith.Scl.Pack.full _p132;
  let _p134 := Transcendence.Arith.Scl.Pack.tail _p133;
  let _p135 := Transcendence.Arith.Scl.Pack.tail _p134;
  let _p136 := Transcendence.Arith.Scl.Pack.tail _p135;
  let _p137 := Transcendence.Arith.Scl.Pack.atomM _p136;
  let _p138 := Transcendence.Arith.Scl.Pack.tail _p136;
  let _p139 := Transcendence.Arith.Scl.Pack.tail _p138;
  let _p140 := Transcendence.Arith.Scl.Pack.tail _p139;
  let _p141 := Transcendence.Arith.Scl.Pack.atomM _p133;
  let _p142 := Transcendence.Arith.Scl.Pack.atomP _p138;
  let _p143 := Transcendence.Arith.Scl.Pack.atomM _p139;
  let _p144 := Transcendence.Arith.Scl.Pack.atomP _p136;
  let _p145 := Transcendence.Arith.Scl.Pack.atomP _p134;
  let _p146 := Transcendence.Arith.Scl.Pack.atomM _p140;
  let _p147 := Transcendence.Arith.Scl.Pack.atomP _p133;
  let _p148 := Transcendence.Arith.Scl.Pack.atomM _p138;
  let _p149 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p150 := Transcendence.Arith.Scl.Pack.Slots.cons |WithLp.ofLp P (0 : Fin (2 : ℕ))| _p149;
  let _p151 := Transcendence.Arith.Scl.Pack.full _p150;
  let _p152 := Transcendence.Arith.Scl.Pack.tail _p151;
  let _p153 := Transcendence.Arith.Scl.Pack.atomM _p152;
  let _p154 := Transcendence.Arith.Scl.Pack.atomM _p151;
  let _p155 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4));
  let _p156 := Transcendence.Arith.Scl.Pack.full _p155;
  Transcendence.Arith.Scl.splitGuard Transcendence.Arith.Scl.RealTerm.zero
    (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
    (fun
        (h_1 :
          Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
            (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)) ↦
      Transcendence.Arith.Scl.splitGuard |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
        (fun (h_2 : Transcendence.Arith.Scl.RealTerm.le |‖P‖| Transcendence.Arith.Scl.RealTerm.zero) ↦
          Transcendence.Arith.Scl.Pack.finish
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLE |t * ell c P| Transcendence.Arith.Scl.RealTerm.zero
                (Transcendence.Arith.Scl.Pack.atomM _p2)
                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
                (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero |t * ell c P|
                  (Transcendence.Arith.Scl.revLt
                    (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero |t * ell c P|)
                    Transcendence.Arith.Scl.RealTerm.zero |ell c P|
                    (Transcendence.Arith.Scl.Rules.mulAbs true t (ell c P)).2.1
                    (Transcendence.Arith.Scl.chainWW |ell c P| (Params.M p ^ (3 : ℕ) * ‖P‖)
                      Transcendence.Arith.Scl.RealTerm.zero (abs_ell_le c P)
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).1
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                              (Params.M p)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                      (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p6))
                                    (Transcendence.Arith.Scl.Pack.atomP _p5)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                (Eq.refl true))
                              (M_large p))))
                        (Transcendence.Arith.Scl.chainWW ‖P‖ |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.1 h_2))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLT (t * ell c P) Transcendence.Arith.Scl.RealTerm.zero _p8
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
                  (Transcendence.Arith.Scl.Pack.concludeLT (t * ell c P) Transcendence.Arith.Scl.RealTerm.zero _p15
                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11)) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLE (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                        Transcendence.Arith.Scl.RealTerm.zero _p16
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p11))
                        (Transcendence.Arith.Scl.chainWW (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          |WithLp.ofLp P (0 : Fin (2 : ℕ))| Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1
                          (Transcendence.Arith.Scl.chainWW |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                            Transcendence.Arith.Scl.RealTerm.zero hx
                            (Transcendence.Arith.Scl.chainWW ‖P‖ |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.1 h_2))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11)) _p17
                          (Transcendence.Arith.Scl.RealTerm.notLe (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                            Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.revEq
                              (Transcendence.Arith.Scl.RealTerm.le (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                Transcendence.Arith.Scl.RealTerm.zero)
                              |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                              (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                              (Transcendence.Arith.Scl.Rules.abs_rules true
                                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.2.1
                              (Transcendence.Arith.Scl.Pack.concludeLT
                                (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                                |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                (Transcendence.Arith.Scl.Pack.atomM _p20) (Transcendence.Arith.Scl.Pack.atomM _p21)
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                    (Transcendence.Arith.Scl.Pack.atomP _p20) h_1)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                    (Transcendence.Arith.Scl.Pack.atomP _p21)
                                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                      (Params.M p ^ (4 : ℕ) * ‖P‖) |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ))
                                                    ‖P‖).2.2.2.2.1
                                        (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                                        (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                          hx))
                                      (Transcendence.Arith.Scl.Asym.realNLe
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P| (Params.M p ^ (4 : ℕ) * ‖P‖)
                                        h))))
                                (Eq.refl true)))))
                        (Transcendence.Arith.Scl.Pack.ofEq (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                          (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                            (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                          _p22 (Transcendence.Arith.Scl.Pack.addP _p23 _p24)
                          (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (0 : Fin (2 : ℕ))) (t * ell c P)))))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)) |t * ell c P|
                  (Transcendence.Arith.Scl.Pack.negM (t * ell c P) _p25) _p26
                  (Transcendence.Arith.Scl.Rules.abs_rules true (t * ell c P)).2.2.1)))
            (Eq.refl true))
        fun (h_2 : Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero |‖P‖|) ↦
        Transcendence.Arith.Scl.splitGuard (Params.M p ^ (4 : ℕ) * ‖P‖)
          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (WithLp.ofLp P (0 : Fin (2 : ℕ))))
          (fun
              (h :
                Transcendence.Arith.Scl.RealTerm.le (Params.M p ^ (4 : ℕ) * ‖P‖)
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (WithLp.ofLp P (0 : Fin (2 : ℕ))))) ↦
            Transcendence.Arith.Scl.Pack.finish
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (nat_lit 594) _p50)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p41))
                        (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                            (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 2485)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                          (Transcendence.Arith.Scl.Pack.atomP _p53) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 2485)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (Transcendence.Arith.Scl.Pack.atomM _p53) _p54
                          (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                            (1 : ℝ) false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                        (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                        (Transcendence.Arith.Scl.Pack.atomM _p43) (Transcendence.Arith.Scl.Pack.atomP _p45)
                        (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2.2.2))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                            (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p48))
                          (Transcendence.Arith.Scl.Pack.atomP _p51)
                          (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.1))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                          (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p46)
                          (Transcendence.Arith.Scl.Pack.atomP _p47)
                          (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.atomM _p44))
                          (Transcendence.Arith.Scl.Pack.atomM _p42))
                        (Transcendence.Arith.Scl.Pack.atomP _p46)
                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                          (nat_lit 125) (Eq.refl true) (Eq.refl true))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p50
                          (Transcendence.Arith.Scl.Pack.atomP _p44) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.atomM _p41))
                          (Transcendence.Arith.Scl.Pack.atomP _p42)
                          (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                            (Eq.refl true))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p47)
                          (Transcendence.Arith.Scl.Pack.atomP _p48)
                          (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                              (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                    (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p6))
                                  (Transcendence.Arith.Scl.Pack.atomP _p5)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                              (Eq.refl true)))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                            (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.Pack.addM
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                            (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p51)
                            (Transcendence.Arith.Scl.Pack.atomM _p40))
                          (Transcendence.Arith.Scl.Pack.atomP _p52)
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2
                            ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.1
                              (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (4 : ℕ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                  |Params.M p|
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                    (Params.M p)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                      (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p4))
                                            (Transcendence.Arith.Scl.Pack.atomP _p6)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p6))
                                          (Transcendence.Arith.Scl.Pack.atomP _p5)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                            (nat_lit 1000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                      (Eq.refl true))
                                    (M_large p))
                                  (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                              h_2)))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                          (Transcendence.Arith.Scl.Pack.atomM _p52)
                          (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p43)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p54))
                          (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1)
                            (Params.M p ^ (4 : ℕ) * ‖P‖) (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                            ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).1
                              ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                    (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                          (Transcendence.Arith.Scl.Pack.atomP _p6)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p6))
                                        (Transcendence.Arith.Scl.Pack.atomP _p5)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p)))
                              (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.revEq
                                  (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero) |‖P‖|
                                  (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                  (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                  (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                    |‖P‖| (Transcendence.Arith.Scl.Pack.atomM _p58)
                                    (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                        (Transcendence.Arith.Scl.Pack.atomP _p58)
                                        (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                          hx))
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                        (Transcendence.Arith.Scl.Pack.atomP _p57) h_2))
                                    (Eq.refl true)))))
                            h)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p45)
                          (Transcendence.Arith.Scl.Pack.atomP _p40)
                          (Transcendence.Arith.Scl.liftLe true |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖ hx
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              (WithLp.ofLp P (0 : Fin (2 : ℕ))) |WithLp.ofLp P (0 : Fin (2 : ℕ))|
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p60)) _p63
                                (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (Params.M p ^ (4 : ℕ) * ‖P‖)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p60))
                                    (Transcendence.Arith.Scl.Pack.atomP _p61)
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).1
                                      ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ)
                                              (Eq.refl true)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (1000 : ℝ) (Params.M p)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1000 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p4))
                                            (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p6)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                (1000 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p6))
                                                (Transcendence.Arith.Scl.Pack.atomP _p5)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                  (nat_lit 1000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                            (Eq.refl true))
                                          (M_large p)))
                                      (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                                        (Transcendence.Arith.Scl.revEq
                                          (Transcendence.Arith.Scl.RealTerm.le ‖P‖
                                            Transcendence.Arith.Scl.RealTerm.zero)
                                          |‖P‖| (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                          (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                            (Transcendence.Arith.Scl.RealTerm.neg ‖P‖) |‖P‖|
                                            (Transcendence.Arith.Scl.Pack.atomM _p58)
                                            (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                                ‖P‖
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                (Transcendence.Arith.Scl.Pack.atomP _p58)
                                                (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                                  |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                                  (Transcendence.Arith.Scl.Rules.abs_rules true
                                                      (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                                  hx))
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                |‖P‖|
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                (Transcendence.Arith.Scl.Pack.atomP _p57) h_2))
                                            (Eq.refl true))))))
                                  (Transcendence.Arith.Scl.Pack.ofLE (Params.M p ^ (4 : ℕ) * ‖P‖)
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                      (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                    _p64 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p65) h))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Rules.abs_rules true
                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.1))))))))
              (Eq.refl true))
          fun
            (h_3 :
              Transcendence.Arith.Scl.RealTerm.lt
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                (Params.M p ^ (4 : ℕ) * ‖P‖)) ↦
          Transcendence.Arith.Scl.Pack.finish
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (nat_lit 594) _p103)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p91))
                        (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                            (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2037)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p85))
                        (Transcendence.Arith.Scl.Pack.atomP _p106) Transcendence.Arith.Scl.Rules.one_rule)))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2037)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p106) _p107
                        (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (1 : ℝ) false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true t)
                          (Transcendence.Arith.Scl.Rules.L true |t|) (Transcendence.Arith.Scl.Pack.atomM _p95)
                          (Transcendence.Arith.Scl.Pack.atomP _p96)
                          (Transcendence.Arith.Scl.Rules.abs_rules true t).2.2.2.2.2))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (ell c P))
                          (Transcendence.Arith.Scl.Rules.L true |ell c P|) (Transcendence.Arith.Scl.Pack.atomM _p89)
                          (Transcendence.Arith.Scl.Pack.atomP _p90)
                          (Transcendence.Arith.Scl.Rules.abs_rules true (ell c P)).2.2.2.2.2)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEq
                        (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|)
                        (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                        (Transcendence.Arith.Scl.Pack.atomM _p101) (Transcendence.Arith.Scl.Pack.atomP _p100)
                        (Transcendence.Arith.Scl.Rules.abs_rules true
                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.2.2))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                        (Transcendence.Arith.Scl.Pack.atomM _p87)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p108)
                        (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.2.1)))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                          (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p99))
                        (Transcendence.Arith.Scl.Pack.atomP _p104)
                        (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.1))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                          (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p94)
                          (Transcendence.Arith.Scl.Pack.atomP _p97)
                          (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.atomM _p93))
                            (Transcendence.Arith.Scl.Pack.atomM _p92))
                          (Transcendence.Arith.Scl.Pack.atomP _p94)
                          (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                            (nat_lit 125) (Eq.refl true) (Eq.refl true))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p103
                        (Transcendence.Arith.Scl.Pack.atomP _p93) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.atomM _p91))
                        (Transcendence.Arith.Scl.Pack.atomP _p92)
                        (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                          (Eq.refl true)))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p97)
                        _p108
                        (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                            (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                  (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p6))
                                (Transcendence.Arith.Scl.Pack.atomP _p5)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                            (Eq.refl true)))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true |t|)
                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p96) _p107
                          (Transcendence.Arith.Scl.Rules.weak_le true |t| (2 : ℝ) ht
                            (Transcendence.Arith.Scl.Rules.abs_rules true t).1
                            (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) Transcendence.Arith.Scl.Rules.one_rule
                                (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                  (1 : ℝ)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                    Transcendence.Arith.Scl.Rules.Scale.logTwo)))))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEq
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                            (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                          (Transcendence.Arith.Scl.Pack.atomM _p88)
                          (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p87)
                            (Transcendence.Arith.Scl.Pack.atomP _p86))
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2
                            ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                              (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                  |Params.M p|
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                    (Params.M p)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                      (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p4))
                                            (Transcendence.Arith.Scl.Pack.atomP _p6)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p6))
                                          (Transcendence.Arith.Scl.Pack.atomP _p5)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                            (nat_lit 1000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                      (Eq.refl true))
                                    (M_large p))
                                  (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                              h_2)))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p104)
                          (Transcendence.Arith.Scl.Pack.atomM _p86))
                        (Transcendence.Arith.Scl.Pack.atomP _p105)
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.1
                            (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (4 : ℕ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                |Params.M p|
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                    (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                          (Transcendence.Arith.Scl.Pack.atomP _p6)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p6))
                                        (Transcendence.Arith.Scl.Pack.atomP _p5)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p))
                                (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                            h_2))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLT
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|)
                        (Transcendence.Arith.Scl.Pack.atomM _p105) (Transcendence.Arith.Scl.Pack.atomP _p101)
                        (Transcendence.Arith.Scl.liftLt true (Params.M p ^ (4 : ℕ) * ‖P‖)
                          |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                          (Transcendence.Arith.Scl.Asym.realNLe |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                            (Params.M p ^ (4 : ℕ) * ‖P‖) h)
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).1
                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                  (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                        (Transcendence.Arith.Scl.Pack.atomP _p6)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p6))
                                      (Transcendence.Arith.Scl.Pack.atomP _p5)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                        (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                  (Eq.refl true))
                                (M_large p)))
                            (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.revEq
                                (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero) |‖P‖|
                                (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                  |‖P‖| (Transcendence.Arith.Scl.Pack.atomM _p58)
                                  (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                      (Transcendence.Arith.Scl.Pack.atomP _p58)
                                      (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                        (Transcendence.Arith.Scl.Rules.abs_rules true
                                            (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                        hx))
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                      (Transcendence.Arith.Scl.Pack.atomP _p57) h_2))
                                  (Eq.refl true)))))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                        (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (t * ell c P))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                        (Transcendence.Arith.Scl.Pack.atomM _p100)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p98)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p107))
                        (Transcendence.Arith.Scl.Rules.compareLe true false true (nat_lit 0) (nat_lit 1)
                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) (t * ell c P)
                          (Transcendence.Arith.Scl.RealTerm.notLe (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                            Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.revEq
                              (Transcendence.Arith.Scl.RealTerm.le (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                Transcendence.Arith.Scl.RealTerm.zero)
                              |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                              (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                              (Transcendence.Arith.Scl.Rules.abs_rules true
                                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.2.1
                              (Transcendence.Arith.Scl.Pack.concludeLT
                                (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                                |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                (Transcendence.Arith.Scl.Pack.atomM _p20) (Transcendence.Arith.Scl.Pack.atomM _p21)
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                    (Transcendence.Arith.Scl.Pack.atomP _p20) h_1)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                    (Transcendence.Arith.Scl.Pack.atomP _p21)
                                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                      (Params.M p ^ (4 : ℕ) * ‖P‖) |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ))
                                                    ‖P‖).2.2.2.2.1
                                        (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                                        (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                          hx))
                                      (Transcendence.Arith.Scl.Asym.realNLe
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P| (Params.M p ^ (4 : ℕ) * ‖P‖)
                                        h))))
                                (Eq.refl true))))
                          (Transcendence.Arith.Scl.Pack.concludeLE (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                              (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                            _p115
                            (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P))
                              (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.negM (t * ell c P)
                                (Transcendence.Arith.Scl.Pack.atomP _p118)))
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (4 : ℕ) * ‖P‖)
                                  |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                  (Transcendence.Arith.Scl.Pack.atomM _p116) (Transcendence.Arith.Scl.Pack.atomP _p119)
                                  (Transcendence.Arith.Scl.Asym.realNLe |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                    (Params.M p ^ (4 : ℕ) * ‖P‖) h))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofEq (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                    (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                      (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                                    _p120 (Transcendence.Arith.Scl.Pack.addP _p121 _p122)
                                    (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                      (t * ell c P)))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofEq |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) _p123 _p115
                                  ((Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.1
                                    h_1))
                                (Transcendence.Arith.Scl.Pack.ofLT
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                  (Params.M p ^ (4 : ℕ) * ‖P‖)
                                  (Transcendence.Arith.Scl.Pack.scaleM (WithLp.ofLp P (0 : Fin (2 : ℕ))) (nat_lit 2)
                                    _p124)
                                  _p125 h_3)))
                            (Eq.refl true)))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true |ell c P|)
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.Pack.atomM _p90) (Transcendence.Arith.Scl.Pack.atomP _p88)
                          (Transcendence.Arith.Scl.liftLe true |ell c P| (Params.M p ^ (3 : ℕ) * ‖P‖) (abs_ell_le c P)
                            ((Transcendence.Arith.Scl.Rules.mulAbs true t (ell c P)).2.1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                |t * ell c P|
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p132)) _p137
                                (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (4 : ℕ) * ‖P‖)
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                        (Transcendence.Arith.Scl.Pack.atomM _p134)
                                        (Transcendence.Arith.Scl.Pack.atomP _p140)
                                        (Transcendence.Arith.Scl.Asym.realNLe
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P| (Params.M p ^ (4 : ℕ) * ‖P‖)
                                          h)))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofEq
                                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                          (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                                          _p141 (Transcendence.Arith.Scl.Pack.addP _p142 _p143)
                                          (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                            (t * ell c P))))
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofLE
                                          (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)) |t * ell c P|
                                          (Transcendence.Arith.Scl.Pack.negM (t * ell c P)
                                            (Transcendence.Arith.Scl.Pack.atomP _p139))
                                          _p144 (Transcendence.Arith.Scl.Rules.abs_rules true (t * ell c P)).2.2.1))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (4 : ℕ) * ‖P‖|
                                        (Params.M p ^ (4 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p135) _p145
                                        ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                    (Params.M p ^ (4 : ℕ) * ‖P‖)).2.2.2.1
                                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ))
                                                        ‖P‖).2.2.2.2.1
                                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                              |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                              (Transcendence.Arith.Scl.Rules.abs_rules true
                                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                              hx))))
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.ofEq
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) _p146 _p147
                                          ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                      (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.1
                                            h_1))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        |Params.M p ^ (4 : ℕ) * ‖P‖|
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p132))
                                        (Transcendence.Arith.Scl.Pack.atomP _p135)
                                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.1
                                          (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (4 : ℕ)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (Params.M p) |Params.M p|
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (1000 : ℝ) (Params.M p)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p6)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                      (1000 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p6))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p5)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ)
                                                        false (nat_lit 1000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                  (Eq.refl true))
                                                (M_large p))
                                              (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                          h_2))
                                      (Transcendence.Arith.Scl.Pack.ofLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                          (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        (Params.M p ^ (4 : ℕ) * ‖P‖)
                                        (Transcendence.Arith.Scl.Pack.scaleM (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (nat_lit 2) _p148)
                                        _p145 h_3))))
                                (Eq.refl true))))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                        (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (t * ell c P))
                          (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true t)
                            (Transcendence.Arith.Scl.Rules.L true (ell c P)))
                          (Transcendence.Arith.Scl.Pack.atomM _p98)
                          (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p95)
                            (Transcendence.Arith.Scl.Pack.atomP _p89))
                          ((Transcendence.Arith.Scl.Rules.mulAbs true t (ell c P)).2.2.2
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero |t * ell c P|
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p132)) _p137
                              (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (4 : ℕ) * ‖P‖)
                                      |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                      (Transcendence.Arith.Scl.Pack.atomM _p134)
                                      (Transcendence.Arith.Scl.Pack.atomP _p140)
                                      (Transcendence.Arith.Scl.Asym.realNLe
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P| (Params.M p ^ (4 : ℕ) * ‖P‖)
                                        h)))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofEq (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                        (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                                        _p141 (Transcendence.Arith.Scl.Pack.addP _p142 _p143)
                                        (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (t * ell c P))))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLE
                                        (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)) |t * ell c P|
                                        (Transcendence.Arith.Scl.Pack.negM (t * ell c P)
                                          (Transcendence.Arith.Scl.Pack.atomP _p139))
                                        _p144 (Transcendence.Arith.Scl.Rules.abs_rules true (t * ell c P)).2.2.1))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (4 : ℕ) * ‖P‖|
                                      (Params.M p ^ (4 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p135) _p145
                                      ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                  (Params.M p ^ (4 : ℕ) * ‖P‖)).2.2.2.1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ))
                                                      ‖P‖).2.2.2.2.1
                                          (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                                          (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                            |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                            (Transcendence.Arith.Scl.Rules.abs_rules true
                                                (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                            hx))))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofEq |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                        (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) _p146 _p147
                                        ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.1
                                          h_1))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      |Params.M p ^ (4 : ℕ) * ‖P‖|
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p132))
                                      (Transcendence.Arith.Scl.Pack.atomP _p135)
                                      ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.1
                                        (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (4 : ℕ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (Params.M p) |Params.M p|
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (1000 : ℝ) (Params.M p)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p6)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                    (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p6))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p5)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                      (nat_lit 1000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                (Eq.refl true))
                                              (M_large p))
                                            (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                        h_2))
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                        (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                      (Params.M p ^ (4 : ℕ) * ‖P‖)
                                      (Transcendence.Arith.Scl.Pack.scaleM (WithLp.ofLp P (0 : Fin (2 : ℕ))) (nat_lit 2)
                                        _p148)
                                      _p145 h_3))))
                              (Eq.refl true))))))))))
            (Eq.refl true))
    fun
      (h_1 :
        Transcendence.Arith.Scl.RealTerm.lt (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
          Transcendence.Arith.Scl.RealTerm.zero) ↦
    Transcendence.Arith.Scl.splitGuard |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
      (fun (h : Transcendence.Arith.Scl.RealTerm.le |‖P‖| Transcendence.Arith.Scl.RealTerm.zero) ↦
        Transcendence.Arith.Scl.Pack.finish
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.ofLE |t * ell c P| Transcendence.Arith.Scl.RealTerm.zero
              (Transcendence.Arith.Scl.Pack.atomM _p2)
              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
              (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero |t * ell c P|
                (Transcendence.Arith.Scl.revLt
                  (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero |t * ell c P|)
                  Transcendence.Arith.Scl.RealTerm.zero |ell c P|
                  (Transcendence.Arith.Scl.Rules.mulAbs true t (ell c P)).2.1
                  (Transcendence.Arith.Scl.chainWW |ell c P| (Params.M p ^ (3 : ℕ) * ‖P‖)
                    Transcendence.Arith.Scl.RealTerm.zero (abs_ell_le c P)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2.2.2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).1
                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ) (Params.M p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                              (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                    (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p6))
                                  (Transcendence.Arith.Scl.Pack.atomP _p5)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                              (Eq.refl true))
                            (M_large p))))
                      (Transcendence.Arith.Scl.chainWW ‖P‖ |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.1 h))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (t * ell c P)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p1)) _p25
                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (t * ell c P)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p11)) _p24 (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                      (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11)) _p23
                      (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                        (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p150)) _p153
                        (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE |WithLp.ofLp P (0 : Fin (2 : ℕ))|
                            Transcendence.Arith.Scl.RealTerm.zero _p154
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p150))
                            (Transcendence.Arith.Scl.chainWW |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                              Transcendence.Arith.Scl.RealTerm.zero hx
                              (Transcendence.Arith.Scl.chainWW ‖P‖ |‖P‖| Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.1 h)))
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                            |WithLp.ofLp P (0 : Fin (2 : ℕ))|
                            (Transcendence.Arith.Scl.Pack.negM (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                              (Transcendence.Arith.Scl.Pack.atomP _p152))
                            (Transcendence.Arith.Scl.Pack.atomP _p151)
                            (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.1))
                        (Eq.refl true)))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                        Transcendence.Arith.Scl.RealTerm.zero _p22
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p11)) h_1)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                        (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                        (Transcendence.Arith.Scl.Pack.addM (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)) _p16
                          (Transcendence.Arith.Scl.Pack.negM (t * ell c P) _p15))
                        _p17 (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (0 : Fin (2 : ℕ))) (t * ell c P)))))
                  (Eq.refl true)))
              (Transcendence.Arith.Scl.Pack.ofLE (t * ell c P) |t * ell c P| _p8 _p26
                (Transcendence.Arith.Scl.Rules.abs_rules true (t * ell c P)).2.1)))
          (Eq.refl true))
      fun (h_2 : Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero |‖P‖|) ↦
      Transcendence.Arith.Scl.splitGuard (Params.M p ^ (4 : ℕ) * ‖P‖)
        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
          (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
        (fun
            (h :
              Transcendence.Arith.Scl.RealTerm.le (Params.M p ^ (4 : ℕ) * ‖P‖)
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                  (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)))))) ↦
          Transcendence.Arith.Scl.Pack.finish
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                    (Transcendence.Arith.Scl.Pack.ofLE
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                        _p50)
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p41))
                      (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                          (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2485)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                        (Transcendence.Arith.Scl.Pack.atomP _p53) Transcendence.Arith.Scl.Rules.one_rule))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2485)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p53) _p54
                        (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (1 : ℝ) false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                      (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                      (Transcendence.Arith.Scl.Pack.atomM _p43) (Transcendence.Arith.Scl.Pack.atomP _p45)
                      (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.2.2.2))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                          (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p48))
                        (Transcendence.Arith.Scl.Pack.atomP _p51)
                        (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.1))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                        (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p46)
                        (Transcendence.Arith.Scl.Pack.atomP _p47)
                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.atomM _p44))
                        (Transcendence.Arith.Scl.Pack.atomM _p42))
                      (Transcendence.Arith.Scl.Pack.atomP _p46)
                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                        (nat_lit 125) (Eq.refl true) (Eq.refl true))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p50
                        (Transcendence.Arith.Scl.Pack.atomP _p44) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.atomM _p41))
                        (Transcendence.Arith.Scl.Pack.atomP _p42)
                        (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                          (Eq.refl true))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p47)
                        (Transcendence.Arith.Scl.Pack.atomP _p48)
                        (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                            (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                  (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p6))
                                (Transcendence.Arith.Scl.Pack.atomP _p5)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                            (Eq.refl true)))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p51)
                          (Transcendence.Arith.Scl.Pack.atomM _p40))
                        (Transcendence.Arith.Scl.Pack.atomP _p52)
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.1
                            (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (4 : ℕ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                |Params.M p|
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                    (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                          (Transcendence.Arith.Scl.Pack.atomP _p6)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p6))
                                        (Transcendence.Arith.Scl.Pack.atomP _p5)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p))
                                (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                            h_2)))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                        (Transcendence.Arith.Scl.Pack.atomM _p52)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p43)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p54))
                        (Transcendence.Arith.Scl.Rules.compareLe true false true (nat_lit 0) (nat_lit 1)
                          (Params.M p ^ (4 : ℕ) * ‖P‖) (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).1
                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                  (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                        (Transcendence.Arith.Scl.Pack.atomP _p6)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p6))
                                      (Transcendence.Arith.Scl.Pack.atomP _p5)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                        (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                  (Eq.refl true))
                                (M_large p)))
                            (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.revEq
                                (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero) |‖P‖|
                                (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                  |‖P‖| (Transcendence.Arith.Scl.Pack.atomM _p58)
                                  (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                      (Transcendence.Arith.Scl.Pack.atomP _p58)
                                      (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                        (Transcendence.Arith.Scl.Rules.abs_rules true
                                            (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                        hx))
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                      (Transcendence.Arith.Scl.Pack.atomP _p57) h_2))
                                  (Eq.refl true)))))
                          h)))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ))|)
                        (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p45)
                        (Transcendence.Arith.Scl.Pack.atomP _p40)
                        (Transcendence.Arith.Scl.liftLe true |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖ hx
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            |WithLp.ofLp P (0 : Fin (2 : ℕ))|
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p150)) _p154
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                Transcendence.Arith.Scl.RealTerm.zero _p153
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p150))
                                (Transcendence.Arith.Scl.Pack.concludeLT (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                  Transcendence.Arith.Scl.RealTerm.zero _p65
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p60))
                                  (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      (Params.M p ^ (4 : ℕ) * ‖P‖)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p60))
                                      (Transcendence.Arith.Scl.Pack.atomP _p61)
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).1
                                        ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ)
                                                (Eq.refl true)).2.1
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (1000 : ℝ) (Params.M p)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p4))
                                              (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p6)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                  (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p6))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p5)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                    (nat_lit 1000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                              (Eq.refl true))
                                            (M_large p)))
                                        (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖
                                          Transcendence.Arith.Scl.RealTerm.zero
                                          (Transcendence.Arith.Scl.revEq
                                            (Transcendence.Arith.Scl.RealTerm.le ‖P‖
                                              Transcendence.Arith.Scl.RealTerm.zero)
                                            |‖P‖| (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                                            (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              (Transcendence.Arith.Scl.RealTerm.neg ‖P‖) |‖P‖|
                                              (Transcendence.Arith.Scl.Pack.atomM _p58)
                                              (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                                  ‖P‖
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p58)
                                                  (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                                    |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                                    (Transcendence.Arith.Scl.Rules.abs_rules true
                                                        (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                                    hx))
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  |‖P‖|
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p57) h_2))
                                              (Eq.refl true))))))
                                    (Transcendence.Arith.Scl.Pack.ofLE (Params.M p ^ (4 : ℕ) * ‖P‖)
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                        (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                      _p64 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p63) h))
                                  (Eq.refl true)))
                              (Transcendence.Arith.Scl.Pack.ofLE
                                (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                |WithLp.ofLp P (0 : Fin (2 : ℕ))|
                                (Transcendence.Arith.Scl.Pack.negM (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                  (Transcendence.Arith.Scl.Pack.atomP _p152))
                                (Transcendence.Arith.Scl.Pack.atomP _p151)
                                (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (0 : Fin (2 : ℕ)))).2.2.1))
                            (Eq.refl true)))))))))
            (Eq.refl true))
        fun
          (h_3 :
            Transcendence.Arith.Scl.RealTerm.lt
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
              (Params.M p ^ (4 : ℕ) * ‖P‖)) ↦
        Transcendence.Arith.Scl.Pack.finish
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                    (Transcendence.Arith.Scl.Pack.ofLE
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                        _p103)
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p91))
                      (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                          (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2037)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p85))
                      (Transcendence.Arith.Scl.Pack.atomP _p106) Transcendence.Arith.Scl.Rules.one_rule)))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2037)
                    (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p106) _p107
                      (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                        false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true t)
                        (Transcendence.Arith.Scl.Rules.L true |t|) (Transcendence.Arith.Scl.Pack.atomM _p95)
                        (Transcendence.Arith.Scl.Pack.atomP _p96)
                        (Transcendence.Arith.Scl.Rules.abs_rules true t).2.2.2.2.2))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (ell c P))
                        (Transcendence.Arith.Scl.Rules.L true |ell c P|) (Transcendence.Arith.Scl.Pack.atomM _p89)
                        (Transcendence.Arith.Scl.Pack.atomP _p90)
                        (Transcendence.Arith.Scl.Rules.abs_rules true (ell c P)).2.2.2.2.2)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|)
                      (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                      (Transcendence.Arith.Scl.Pack.atomM _p101) (Transcendence.Arith.Scl.Pack.atomP _p100)
                      (Transcendence.Arith.Scl.Rules.abs_rules true
                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.2.2))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                      (Transcendence.Arith.Scl.Pack.atomM _p87) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p108)
                      (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.2.1)))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                      (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                        (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p99))
                      (Transcendence.Arith.Scl.Pack.atomP _p104)
                      (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.1))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                        (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p94)
                        (Transcendence.Arith.Scl.Pack.atomP _p97)
                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.atomM _p93))
                          (Transcendence.Arith.Scl.Pack.atomM _p92))
                        (Transcendence.Arith.Scl.Pack.atomP _p94)
                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                          (nat_lit 125) (Eq.refl true) (Eq.refl true))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 767)
                    (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p103
                      (Transcendence.Arith.Scl.Pack.atomP _p93) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3)
                        (Transcendence.Arith.Scl.Pack.atomM _p91))
                      (Transcendence.Arith.Scl.Pack.atomP _p92)
                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1000 : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p97)
                      _p108
                      (Transcendence.Arith.Scl.liftLe true (1000 : ℝ) (Params.M p) (M_large p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                          (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                (Transcendence.Arith.Scl.Pack.atomM _p6))
                              (Transcendence.Arith.Scl.Pack.atomP _p5)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                          (Eq.refl true)))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true |t|)
                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p96) _p107
                        (Transcendence.Arith.Scl.Rules.weak_le true |t| (2 : ℝ) ht
                          (Transcendence.Arith.Scl.Rules.abs_rules true t).1
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) Transcendence.Arith.Scl.Rules.one_rule
                              (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                (1 : ℝ)
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                  Transcendence.Arith.Scl.Rules.Scale.logTwo)))))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEq
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                        (Transcendence.Arith.Scl.Pack.atomM _p88)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p87)
                          (Transcendence.Arith.Scl.Pack.atomP _p86))
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2
                          ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.1
                            (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (3 : ℕ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                |Params.M p|
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                  (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                    (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                          (Transcendence.Arith.Scl.Pack.atomP _p6)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p6))
                                        (Transcendence.Arith.Scl.Pack.atomP _p5)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                          (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                    (Eq.refl true))
                                  (M_large p))
                                (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                            h_2)))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                        (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                      (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                        (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p104)
                        (Transcendence.Arith.Scl.Pack.atomM _p86))
                      (Transcendence.Arith.Scl.Pack.atomP _p105)
                      ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.2
                        ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.1
                          (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (4 : ℕ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                              |Params.M p|
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (1000 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                  (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                        (Transcendence.Arith.Scl.Pack.atomP _p6)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p6))
                                      (Transcendence.Arith.Scl.Pack.atomP _p5)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                        (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                  (Eq.refl true))
                                (M_large p))
                              (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                          h_2))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofLT
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ) * ‖P‖))
                      (Transcendence.Arith.Scl.Rules.L true |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|)
                      (Transcendence.Arith.Scl.Pack.atomM _p105) (Transcendence.Arith.Scl.Pack.atomP _p101)
                      (Transcendence.Arith.Scl.liftLt true (Params.M p ^ (4 : ℕ) * ‖P‖)
                        |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                        (Transcendence.Arith.Scl.Asym.realNLe |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                          (Params.M p ^ (4 : ℕ) * ‖P‖) h)
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ)) ‖P‖).1
                          ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                              (Params.M p)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p4))
                                (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p4))
                                      (Transcendence.Arith.Scl.Pack.atomP _p6) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ)) (1000 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p6))
                                    (Transcendence.Arith.Scl.Pack.atomP _p5)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000)
                                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                (Eq.refl true))
                              (M_large p)))
                          (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.revEq
                              (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero) |‖P‖|
                              (Transcendence.Arith.Scl.RealTerm.neg ‖P‖)
                              (Transcendence.Arith.Scl.Rules.abs_rules true ‖P‖).2.2.2.2.1
                              (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.neg ‖P‖) |‖P‖|
                                (Transcendence.Arith.Scl.Pack.atomM _p58) (Transcendence.Arith.Scl.Pack.atomM _p57)
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero ‖P‖
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                    (Transcendence.Arith.Scl.Pack.atomP _p58)
                                    (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                      |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                      (Transcendence.Arith.Scl.Rules.abs_rules true (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                      hx))
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero |‖P‖|
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                                    (Transcendence.Arith.Scl.Pack.atomP _p57) h_2))
                                (Eq.refl true)))))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                    (Transcendence.Arith.Scl.Pack.ofLE
                      (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (t * ell c P))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p100)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p98)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p107))
                      (Transcendence.Arith.Scl.Rules.compareLe true true false (nat_lit 0) (nat_lit 1)
                        (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P) (t * ell c P)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p155))
                          (Transcendence.Arith.Scl.Pack.negM (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                            (Transcendence.Arith.Scl.Pack.atomP _p156))
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.ofLT (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                            Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p156)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p155)) h_1)
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.Pack.concludeLE
                          (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (t * ell c P)) _p120
                          (Transcendence.Arith.Scl.Pack.scaleM (t * ell c P) (nat_lit 2) _p122) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (4 : ℕ) * ‖P‖)
                                |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                (Transcendence.Arith.Scl.Pack.atomM _p116) (Transcendence.Arith.Scl.Pack.atomP _p119)
                                (Transcendence.Arith.Scl.Asym.realNLe |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                  (Params.M p ^ (4 : ℕ) * ‖P‖) h))
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                    (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                                  (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                  (Transcendence.Arith.Scl.Pack.addM (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                    (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)) _p124
                                    (Transcendence.Arith.Scl.Pack.negM (t * ell c P)
                                      (Transcendence.Arith.Scl.Pack.atomP _p118)))
                                  _p115
                                  (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                    (t * ell c P)))))
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofEq |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                                _p123 _p120
                                ((Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.2.1
                                  (Transcendence.Arith.Scl.RealTerm.weaken
                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                    Transcendence.Arith.Scl.RealTerm.zero h_1)))
                              (Transcendence.Arith.Scl.Pack.ofLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                  (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                (Params.M p ^ (4 : ℕ) * ‖P‖)
                                (Transcendence.Arith.Scl.Pack.scaleM
                                  (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)))) (nat_lit 2)
                                  (Transcendence.Arith.Scl.Pack.negM (WithLp.ofLp P (0 : Fin (2 : ℕ))) _p121))
                                _p125 h_3)))
                          (Eq.refl true)))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true |ell c P|)
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Pack.atomM _p90) (Transcendence.Arith.Scl.Pack.atomP _p88)
                        (Transcendence.Arith.Scl.liftLe true |ell c P| (Params.M p ^ (3 : ℕ) * ‖P‖) (abs_ell_le c P)
                          ((Transcendence.Arith.Scl.Rules.mulAbs true t (ell c P)).2.1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero |t * ell c P|
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p132)) _p137
                              (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (4 : ℕ) * ‖P‖)
                                      |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                      (Transcendence.Arith.Scl.Pack.atomM _p134)
                                      (Transcendence.Arith.Scl.Pack.atomP _p140)
                                      (Transcendence.Arith.Scl.Asym.realNLe
                                        |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P| (Params.M p ^ (4 : ℕ) * ‖P‖)
                                        h)))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                                        (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                        (Transcendence.Arith.Scl.Pack.addM (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)) _p148
                                          (Transcendence.Arith.Scl.Pack.negM (t * ell c P)
                                            (Transcendence.Arith.Scl.Pack.atomP _p139)))
                                        _p147
                                        (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                          (t * ell c P))))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLE (t * ell c P) |t * ell c P| _p143 _p144
                                        (Transcendence.Arith.Scl.Rules.abs_rules true (t * ell c P)).2.1))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (4 : ℕ) * ‖P‖|
                                      (Params.M p ^ (4 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p135) _p145
                                      ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                  (Params.M p ^ (4 : ℕ) * ‖P‖)).2.2.2.1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ))
                                                      ‖P‖).2.2.2.2.1
                                          (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                                          (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                            |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                            (Transcendence.Arith.Scl.Rules.abs_rules true
                                                (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                            hx))))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofEq |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                        (Transcendence.Arith.Scl.RealTerm.neg
                                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                                        _p146 _p141
                                        ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                      (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.2.1
                                          (Transcendence.Arith.Scl.RealTerm.weaken
                                            (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                            Transcendence.Arith.Scl.RealTerm.zero h_1)))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      |Params.M p ^ (4 : ℕ) * ‖P‖|
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p132))
                                      (Transcendence.Arith.Scl.Pack.atomP _p135)
                                      ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.1
                                        (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (4 : ℕ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (Params.M p) |Params.M p|
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (1000 : ℝ) (Params.M p)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p6)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                    (1000 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p6))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p5)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                      (nat_lit 1000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                                (Eq.refl true))
                                              (M_large p))
                                            (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                        h_2))
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                        (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                      (Params.M p ^ (4 : ℕ) * ‖P‖)
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                        (nat_lit 2)
                                        (Transcendence.Arith.Scl.Pack.negM (WithLp.ofLp P (0 : Fin (2 : ℕ))) _p142))
                                      _p145 h_3))))
                              (Eq.refl true))))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (t * ell c P))
                        (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true t)
                          (Transcendence.Arith.Scl.Rules.L true (ell c P)))
                        (Transcendence.Arith.Scl.Pack.atomM _p98)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p95)
                          (Transcendence.Arith.Scl.Pack.atomP _p89))
                        ((Transcendence.Arith.Scl.Rules.mulAbs true t (ell c P)).2.2.2
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero |t * ell c P|
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p132)) _p137
                            (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLT (Params.M p ^ (4 : ℕ) * ‖P‖)
                                    |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                    (Transcendence.Arith.Scl.Pack.atomM _p134)
                                    (Transcendence.Arith.Scl.Pack.atomP _p140)
                                    (Transcendence.Arith.Scl.Asym.realNLe
                                      |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P| (Params.M p ^ (4 : ℕ) * ‖P‖) h)))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.add (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)))
                                      (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                      (Transcendence.Arith.Scl.Pack.addM (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                        (Transcendence.Arith.Scl.RealTerm.neg (t * ell c P)) _p148
                                        (Transcendence.Arith.Scl.Pack.negM (t * ell c P)
                                          (Transcendence.Arith.Scl.Pack.atomP _p139)))
                                      _p147
                                      (Transcendence.Arith.Scl.Rules.sub_rule (WithLp.ofLp P (0 : Fin (2 : ℕ)))
                                        (t * ell c P))))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofLE (t * ell c P) |t * ell c P| _p143 _p144
                                      (Transcendence.Arith.Scl.Rules.abs_rules true (t * ell c P)).2.1))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofEq |Params.M p ^ (4 : ℕ) * ‖P‖|
                                    (Params.M p ^ (4 : ℕ) * ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p135) _p145
                                    ((Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p ^ (4 : ℕ) * ‖P‖)).2.2.2.1
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ))
                                                    ‖P‖).2.2.2.2.1
                                        (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                                        (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                          |WithLp.ofLp P (0 : Fin (2 : ℕ))| ‖P‖
                                          (Transcendence.Arith.Scl.Rules.abs_rules true
                                              (WithLp.ofLp P (0 : Fin (2 : ℕ)))).1
                                          hx))))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofEq |WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P|
                                      (Transcendence.Arith.Scl.RealTerm.neg
                                        (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P))
                                      _p146 _p141
                                      ((Transcendence.Arith.Scl.Rules.abs_rules true
                                                    (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)).2.2.2.2.1
                                        (Transcendence.Arith.Scl.RealTerm.weaken
                                          (WithLp.ofLp P (0 : Fin (2 : ℕ)) - t * ell c P)
                                          Transcendence.Arith.Scl.RealTerm.zero h_1)))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    |Params.M p ^ (4 : ℕ) * ‖P‖|
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p132))
                                    (Transcendence.Arith.Scl.Pack.atomP _p135)
                                    ((Transcendence.Arith.Scl.Rules.mulAbs true (Params.M p ^ (4 : ℕ)) ‖P‖).2.2.1
                                      (Transcendence.Arith.Scl.Rules.powAbs (Params.M p) (4 : ℕ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (Params.M p) |Params.M p|
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (1000 : ℝ) (Params.M p)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (1000 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p4))
                                              (Transcendence.Arith.Scl.Pack.atomM _p5) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p4))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p6)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
                                                  (1000 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p6))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p5)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false
                                                    (nat_lit 1000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))
                                              (Eq.refl true))
                                            (M_large p))
                                          (Transcendence.Arith.Scl.Rules.abs_rules true (Params.M p)).2.1))
                                      h_2))
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                      (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ)))))
                                    (Params.M p ^ (4 : ℕ) * ‖P‖)
                                    (Transcendence.Arith.Scl.Pack.scaleM
                                      (Transcendence.Arith.Scl.RealTerm.neg (WithLp.ofLp P (0 : Fin (2 : ℕ))))
                                      (nat_lit 2)
                                      (Transcendence.Arith.Scl.Pack.negM (WithLp.ofLp P (0 : Fin (2 : ℕ))) _p142))
                                    _p145 h_3))))
                            (Eq.refl true))))))))))
          (Eq.refl true)
)

/-! ## Slope geometry -/

/-- Second-to-first coordinate ratio (`ell/s`) as a function of slope. -/
def ratio (t : ℝ) : ℝ := (t - c.Ix.hi) / c.gap

lemma strictMono_ratio : StrictMono c.ratio := by
  intro a b hab
  exact (div_lt_div_iff_of_pos_right c.gap_pos).mpr (by linarith)

lemma ell_of_ratio {P : Plane} (h : 0 < P 0) :
    c.ell P = c.ratio (P 1 / P 0) * P 0 := by
  rw [ell_eq, ratio]
  field_simp

lemma ell_bit {P : Plane} (hx : c.Ix.interior P) :
    -(ρ p ^ 2) * P 0 ≤ c.ell P ∧ c.ell P ≤ 0 := by
  rw [c.ell_of_ratio hx.1]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hx.1.le, mul_nonpos_of_nonpos_of_nonneg ?_ hx.1.le⟩
  · apply (le_div_iff₀ c.gap_pos).mpr
    have h : c.Ix.hi - c.Ix.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.nx
    linarith only [h, hx.2.1]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2.2]) c.gap_pos.le

lemma ell_anchor {P : Plane} (hy : c.Iy.interior P) :
    P 0 ≤ c.ell P ∧ c.ell P ≤ (1 + ρ p ^ 2) * P 0 := by
  rw [c.ell_of_ratio hy.1]
  constructor
  · apply le_mul_of_one_le_left hy.1.le
    apply (le_div_iff₀ c.gap_pos).mpr
    rw [gap]
    linarith only [hy.2.1]
  · refine mul_le_mul_of_nonneg_right ((div_le_iff₀ c.gap_pos).mpr ?_) hy.1.le
    have h : c.Iy.hi - c.Iy.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.ny
    linarith only [h, hy.2.2, show c.gap = c.Iy.lo - c.Ix.hi from rfl]

lemma ratio_output {t : ℝ} (ht : t ∈ Set.Icc c.Iw.lo c.Iw.hi) :
    c.ratio t ∈ Set.Icc (1 - 2 * ρ p) (1 - ρ p / 2) := by
  unfold ρ
  rw [show 2 * (1 / (p.q : ℝ)) = 2 / p.q by ring,
    show 1 / (p.q : ℝ) / 2 = 1 / (2 * p.q) by ring]
  exact c.triple.fw t ht

lemma ell_output {P : Plane} (hw : c.Iw.interior P) :
    (1 - 2 * ρ p) * P 0 ≤ c.ell P := by
  rw [c.ell_of_ratio hw.1]
  exact mul_le_mul_of_nonneg_right (c.ratio_output ⟨hw.2.1.le, hw.2.2.le⟩).1 hw.1.le

/-- Lower endpoint of times in the output sector. -/
def openTime : ℝ := (c.ratio c.Iw.hi)⁻¹

/-- Upper endpoint of times in the output sector. -/
def closeTime : ℝ := (c.ratio c.Iw.lo)⁻¹

private lemma ratio_lo : 1 - 2 * ρ p ≤ c.ratio c.Iw.lo :=
  (c.ratio_output ⟨le_rfl, c.Iw.sep.le⟩).1

private lemma ratio_hi : c.ratio c.Iw.hi ≤ 1 - ρ p / 2 :=
  (c.ratio_output ⟨c.Iw.sep.le, le_rfl⟩).2

private lemma pos_lo : 0 < c.ratio c.Iw.lo := by
  linarith only [rates p, c.ratio_lo]

private lemma pos_hi : 0 < c.ratio c.Iw.hi :=
  c.pos_lo.trans (c.strictMono_ratio c.Iw.sep)

lemma output_times :
    1 + ρ p / 2 ≤ c.openTime ∧ c.openTime < c.closeTime ∧
      c.closeTime ≤ 1 + 2.5 * ρ p := by
  rcases rates p with ⟨hr, hr', _⟩
  refine ⟨?_, (inv_lt_inv₀ c.pos_hi c.pos_lo).mpr (c.strictMono_ratio c.Iw.sep), ?_⟩
  · rw [openTime, ← one_div]
    apply (le_div_iff₀ c.pos_hi).mpr
    refine (mul_le_mul_of_nonneg_left c.ratio_hi (by positivity)).trans ?_
    nlinarith
  · rw [closeTime, ← one_div]
    apply (div_le_iff₀ c.pos_lo).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c.ratio_lo (by positivity))
    nlinarith

lemma interior_output_iff {P : Plane} (h : 0 < P 0) :
    c.Iw.interior P ↔ c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
  rw [openTime, closeTime, inv_mul_lt_iff₀ c.pos_hi, lt_inv_mul_iff₀ c.pos_lo,
    ell_of_ratio _ h, mul_lt_mul_iff_left₀ h, mul_lt_mul_iff_left₀ h,
    c.strictMono_ratio.lt_iff_lt, c.strictMono_ratio.lt_iff_lt]
  exact ((and_iff_right h).trans and_comm)

/-- In the bit sector the Euclidean size is controlled by the horizontal coordinate. -/
lemma norm_bit {P : Plane} (hx : c.Ix.interior P) : ‖P‖ ≤ (1 + p.M) * P 0 := by
  have h1 := (lt_div_iff₀ hx.1).mp (c.triple.Mx.1.trans_lt hx.2.1)
  have h2 := (div_lt_iff₀ hx.1).mp (hx.2.2.trans_le c.triple.Mx.2)
  have hp := hx.1
  have hm : 0 ≤ p.M := by linarith only [M_large p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm_sq]
  have : P 1 ^ 2 ≤ (p.M * P 0) ^ 2 := sq_le_sq' (by linarith only [h1]) h2.le
  linarith only [this, mul_nonneg hm (sq_nonneg (P 0))]

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
