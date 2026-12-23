module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Aperture
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# The two costs: integrands and pointwise comparison

This follows t:sat, with the extra input wall W(−T,−1) used to simplify
accounting. Our taper lies inside the band. The conditioning probe bill,
reflected and scaled, thus lies inside the q-adic shell. The available
`depth` on b should cover both this bill and a secant `gain` on the aperture.
We put the gain in only on the inner band. There the output probe, when
scaled to c(1+σ), can get its full depth transmitted to b by transferred
depth for o−b. Later we will compare costs in order to charge for this
transmission.

Pointwise on the shell:

```
  completion deficit + reflected bill + gain ≤ major
```

where `major` is homogeneous, with angular integral close to that of
the mirror integrand (r−s on 0 < s < r). Thus, combined with a mirror
lower bound on the copy cost, this should require payment for (almost)
the integral of the gain.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## The horizontal probing profile

We taper ψ to zero *inside* the trim budget, both on the conditioning probe
and on the output probe. In particular the conditioning probe is supported
on the exact horizontal band [1,q].
-/

section

lemma kpos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.k_pos

include p in
lemma qtwo : (2 : ℝ) ≤ q := by exact_mod_cast p.q_ge

include p in
lemma qone : (1 : ℝ) ≤ q := le_trans (by norm_num) (qtwo p)

/-- ψ with a cutoff at distance `a` from each endpoint. -/
def taper (a s : ℝ) : ℝ :=
  max (min (p.psi s) (p.B ^ 4 * min (s - (1 + a)) (q - a - s))) 0

variable {a s : ℝ}

lemma taper_nonneg : 0 ≤ taper p a s := le_max_right _ _

lemma taper_pos (h : 0 < taper p a s) :
    1 + a < s ∧ s < q - a ∧ taper p a s ≤ p.psi s := by
  have ht := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hm := pos_of_mul_pos_right (lt_min_iff.mp ht).2 (pow_nonneg p.B_pos.le _)
  exact ⟨sub_pos.mp (lt_min_iff.mp hm).1, sub_pos.mp (lt_min_iff.mp hm).2,
    (max_eq_left ht.le).le.trans (min_le_left _ _)⟩

lemma taper_eq (ha : 0 ≤ a) (hs : 1 + a + p.eta / 4 ≤ s)
    (hs' : s ≤ q - a - p.eta / 4) :
    taper p a s = p.psi s := by
  have heta := p.eta_pos
  have hs₁ : 1 ≤ s := by linarith
  have hs₂ : s ≤ q := by linarith
  have hm : p.psi s ≤ p.B ^ 4 * min (s - (1 + a)) (q - a - s) := by
    calc
      _ ≤ (q : ℝ) := (p.psi_upper (by positivity)).trans hs₂
      _ ≤ p.B ^ 4 * (p.eta / 4) := by exact (
Classical.byContradiction fun (h : ¬(↑q : ℝ) ≤ Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 33712));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4)) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))) _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.full _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.atomP _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.full _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p34 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.full _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.atomP _p22;
  let _p48 := Transcendence.Arith.Scl.Pack.atomM _p41;
  let _p49 := Transcendence.Arith.Scl.Pack.atomM _p22;
  let _p50 := Transcendence.Arith.Scl.Pack.atomM _p40;
  let _p51 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.full _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p56 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))) _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.full _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p19) _p28
                (Transcendence.Arith.Scl.liftLe true ((100 : ℝ) * (↑q : ℝ)) (Params.B p) (Params.q_bound p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((100 : ℝ) * (↑q : ℝ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p30))
                    (Transcendence.Arith.Scl.Pack.atomM _p31) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p30))
                          (Transcendence.Arith.Scl.Pack.atomP _p32)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p34))
                              (Transcendence.Arith.Scl.Pack.atomM _p35) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p34))
                                    (Transcendence.Arith.Scl.Pack.atomP _p36) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.atomM _p36))
                                  (Transcendence.Arith.Scl.Pack.atomP _p35)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ)) ((100 : ℝ) * (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                          (Transcendence.Arith.Scl.Pack.atomM _p32))
                        (Transcendence.Arith.Scl.Pack.atomP _p31)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 2293)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p18))
                (Transcendence.Arith.Scl.Pack.atomP _p46) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 2293)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p46) (Transcendence.Arith.Scl.Pack.atomP _p41)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p27))
                  (Transcendence.Arith.Scl.Pack.atomP _p38)
                  (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p24))
                  (Transcendence.Arith.Scl.Pack.atomP _p26)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.atomP _p23))
                (Transcendence.Arith.Scl.Pack.atomP _p25) (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 4))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p24) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p28)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p47)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 511)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p48 _p47
                  (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p45)
                  (Transcendence.Arith.Scl.Pack.atomP _p21)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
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
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 4) _p49)
                  (Transcendence.Arith.Scl.Pack.atomM _p43))
                (Transcendence.Arith.Scl.Pack.atomP _p45)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 2) _p49)
                  (Transcendence.Arith.Scl.Pack.atomM _p42))
                (Transcendence.Arith.Scl.Pack.atomP _p44)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                  (Eq.refl true) (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4) _p50)
                (Transcendence.Arith.Scl.Pack.atomP _p43)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 2) _p50)
                  (Transcendence.Arith.Scl.Pack.atomP _p42)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p48)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p40))
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p21) _p28
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                    (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                          (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p54))
                        (Transcendence.Arith.Scl.Pack.atomP _p53)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.atomM _p20) (Transcendence.Arith.Scl.Pack.atomM _p44))
                (Transcendence.Arith.Scl.Pack.atomP _p19)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                      (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                      (Eq.refl true)).1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p34))
                      (Transcendence.Arith.Scl.Pack.atomM _p35) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p34))
                            (Transcendence.Arith.Scl.Pack.atomP _p36) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                            (Transcendence.Arith.Scl.Pack.atomM _p36))
                          (Transcendence.Arith.Scl.Pack.atomP _p35)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4)))
                (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
                  (Transcendence.Arith.Scl.Pack.atomM _p26) (Transcendence.Arith.Scl.Pack.atomM _p25))
                (Transcendence.Arith.Scl.Pack.atomP _p37)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                      (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 4)
                      (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false (nat_lit 1)
                        (nat_lit 4)
                        (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))
                      (Eq.refl true)).1
                  ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).2.1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                        (Params.B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                          (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p54))
                              (Transcendence.Arith.Scl.Pack.atomP _p53)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Params.B_ge p)))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))
                  (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p39)
                  (Transcendence.Arith.Scl.Pack.atomP _p20)
                  (Transcendence.Arith.Scl.liftLt true (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                    (↑q : ℝ)
                    (Transcendence.Arith.Scl.Asym.realNLe (↑q : ℝ)
                      (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))) h)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                      (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 3)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                          (Transcendence.Arith.Scl.Pack.atomP _p58)
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (4 : ℕ))
                                (Params.B p ^ (2 : ℕ))⁻¹).1
                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                  (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                        (Transcendence.Arith.Scl.Pack.atomP _p54)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                      ((10 : ℝ) ^ (4 : ℕ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p54))
                                      (Transcendence.Arith.Scl.Pack.atomP _p53)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                        (nat_lit 10000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                  (Eq.refl true))
                                (Params.B_ge p)))
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).2.1
                              ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                    (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                          (Transcendence.Arith.Scl.Pack.atomP _p54)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p54))
                                        (Transcendence.Arith.Scl.Pack.atomP _p53)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                          (nat_lit 10000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Params.B_ge p))))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                            (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))
                          (Transcendence.Arith.Scl.Pack.atomM _p58)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomP _p57))
                          (Transcendence.Arith.Scl.Monomial.Proof.dist (Params.B p ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                            (Params.B p ^ (2 : ℕ))⁻¹
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                              (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))
                            (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.Monomial.Proof.scale (Params.B p ^ (4 : ℕ)) (nat_lit 4)
                              ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                              (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.join
                                (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                                (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge (Params.B p ^ (4 : ℕ))
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) (Params.B p ^ (4 : ℕ) * (1 : ℝ))
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                  (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (4 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeL (Params.B p ^ (4 : ℕ)) (1 : ℝ)
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.left
                                      ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge (Params.B p ^ (4 : ℕ))
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) (Params.B p ^ (4 : ℕ) * (1 : ℝ))
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                  (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (4 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeL (Params.B p ^ (4 : ℕ)) (1 : ℝ)
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.left
                                      ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))))))
                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                              (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹))
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                              (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 3)
                              (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false
                                (nat_lit 1) (nat_lit 4)
                                (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                    (Transcendence.Arith.Scl.Pack.atomM _p38) (Transcendence.Arith.Scl.Pack.atomM _p37))
                  (Transcendence.Arith.Scl.Pack.atomP _p39)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (4 : ℕ))
                                            ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                      (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 3)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                          (Transcendence.Arith.Scl.Pack.atomP _p58)
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (4 : ℕ))
                                (Params.B p ^ (2 : ℕ))⁻¹).1
                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                  (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                        (Transcendence.Arith.Scl.Pack.atomP _p54)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                      ((10 : ℝ) ^ (4 : ℕ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p54))
                                      (Transcendence.Arith.Scl.Pack.atomP _p53)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                        (nat_lit 10000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                  (Eq.refl true))
                                (Params.B_ge p)))
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).2.1
                              ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                    (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                          (Transcendence.Arith.Scl.Pack.atomP _p54)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p54))
                                        (Transcendence.Arith.Scl.Pack.atomP _p53)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                          (nat_lit 10000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Params.B_ge p))))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                            (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))
                          (Transcendence.Arith.Scl.Pack.atomM _p58)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomP _p57))
                          (Transcendence.Arith.Scl.Monomial.Proof.dist (Params.B p ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                            (Params.B p ^ (2 : ℕ))⁻¹
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                              (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))
                            (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.Monomial.Proof.scale (Params.B p ^ (4 : ℕ)) (nat_lit 4)
                              ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                              (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.join
                                (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                                (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge (Params.B p ^ (4 : ℕ))
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) (Params.B p ^ (4 : ℕ) * (1 : ℝ))
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                  (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (4 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeL (Params.B p ^ (4 : ℕ)) (1 : ℝ)
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.left
                                      ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge (Params.B p ^ (4 : ℕ))
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) (Params.B p ^ (4 : ℕ) * (1 : ℝ))
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                  (Params.B p ^ (4 : ℕ) * ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single (Params.B p ^ (4 : ℕ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeL (Params.B p ^ (4 : ℕ)) (1 : ℝ)
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ))
                                    (Transcendence.Arith.Scl.Monomial.Proof.left
                                      ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹ * (1 : ℝ)))))))
                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                              (Params.B p ^ (4 : ℕ) * (Params.B p ^ (2 : ℕ))⁻¹))
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                              (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 3)
                              (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false
                                (nat_lit 1) (nat_lit 4)
                                (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))))))
                      (Eq.refl true))))))))))
    (Eq.refl true)
)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith))
        (pow_nonneg p.B_pos.le _)
  rw [taper, min_eq_left hm, max_eq_left (p.psi_nonneg hs₁ hs₂)]

lemma taper_bdd (ha : 0 ≤ a) : taper p a s ≤ q := by
  rcases le_or_gt (taper p a s) 0 with h | h
  · exact h.trans (by positivity)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p h
  exact hle.trans ((p.psi_upper (by linarith)).trans (by linarith))

lemma taper_lipschitz (a : ℝ) :
    LipschitzWith ⟨p.B ^ 4, pow_nonneg p.B_pos.le _⟩ (taper p a) := by
  have left := LipschitzWith.id.sub (.const (1 + a))
  have right := (LipschitzWith.const (q - a)).sub .id
  have edge := (lipschitzWith_smul (p.B ^ 4)).comp (left.min right)
  refine ((p.psi_lipschitz.min edge).max (.const 0)).weaken ?_
  rw [add_zero, zero_add, max_self, mul_one]
  refine max_le (max_le ?_ ?_) bot_le
  · change (1 : ℝ) ≤ p.B ^ 4
    exact one_le_pow₀ (le_trans (by norm_num) p.B_ge)
  · change ‖p.B ^ 4‖ ≤ p.B ^ 4
    rw [Real.norm_of_nonneg (pow_nonneg p.B_pos.le _)]

@[fun_prop] lemma continuous_taper (a : ℝ) : Continuous (taper p a) :=
  (taper_lipschitz p a).continuous

end

/-! ## The conditioning bill -/

/-- Conditioning probe on Y. -/
def seed (P : Plane) := p.c * taper p 0 (P 0)

/-- Available via the input walls (after weakening). -/
def yWall (P : Plane) := max (max (P 0 + P 1) (-p.T * P 0 - P 1)) 0

def bill (P : Plane) := max (seed p P - yWall p P) 0

/-! ## The shell, available depth and completion deficit -/

def rho (P : Plane) :=
  max |P 0| (|P 1| / (p.T + 1)) / p.k

def shell : Set Plane := rho p ⁻¹' Set.Icc 1 q

/-- Baseline depth of b available by conditioning and powering. -/
def baseline (P : Plane) := p.c * p.k * taper p 0 (P 0 / p.k)

/-- Reflected, rescaled bill. -/
def reclaim (P : Plane) :=
  max (baseline p P - max (max (P 0 - P 1) (P 1 - p.T * P 0)) 0) 0

def beta := 1 - 3 * q * p.eta

def band : Set ℝ := Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta)

/-- Region of the targeted gain. -/
def target : Set Plane := (rho p ⁻¹' band p) ∩ aperture

def gain : Plane → ℝ :=
  (target p).indicator (fun P => p.c * p.sigma * beta p * P 0)

/-- Available via the common wall W(−1,0). -/
def wall (P : Plane) := max (-p.W * P 0) 0

def depth (P : Plane) := wall p P + reclaim p P + gain p P

def deficit (P : Plane) := max (P 1 - P 0 - depth p P) 0

/-- Homogeneous majorant; close to mirror integrand. -/
def major (P : Plane) :=
  max (P 1 - P 0 - wall p P)
    (max (2 * p.c * P 0 - max (P 0 - P 1) 0) 0)

/-! ## Elementary facts -/

private lemma B_ge : 1 ≤ p.B := le_trans (by norm_num) p.B_ge

lemma T_ge : 3 ≤ p.T :=
  (le_trans (by norm_num) p.B_ge).trans (le_self_pow₀ (B_ge p) (by decide))

lemma W_ge : 1 ≤ p.W := one_le_pow₀ (B_ge p)

lemma sigma_le : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))

lemma c_le : p.c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))

lemma beta_nonneg : 0 ≤ beta p := by
  rw [beta, Params.eta, sub_nonneg, ← div_eq_mul_inv, div_le_one (pow_pos p.B_pos _)]
  exact le_trans (by linarith [p.q_bound, qtwo p]) (le_self_pow₀ (B_ge p) (by decide))

lemma beta_le : beta p ≤ 1 :=
  sub_le_self _ (mul_nonneg (by positivity) p.eta_pos.le)

lemma endpoints : 1 + 2 * p.eta ≤ q - 2 * p.eta := by
  have : p.eta ≤ 4⁻¹ := inv_anti₀ (by norm_num)
    (le_trans (le_trans (by norm_num) p.B_ge) (le_self_pow₀ (B_ge p) (by decide)))
  linarith [qtwo p]

variable {P : Plane}

lemma band_subset : band p ⊆ Set.Icc 1 q :=
  Set.Icc_subset_Icc (by linarith [p.eta_pos]) (by linarith [p.eta_pos])

lemma rho_pos (h : P ≠ 0) : 0 < rho p P := by
  suffices 0 < max |P 0| (|P 1| / (p.T + 1)) from div_pos this (kpos p)
  rw [lt_max_iff, abs_pos, div_pos_iff_of_pos_right (by linarith [T_ge p]), abs_pos]
  contrapose! h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

private lemma rho_eq (hs : 0 ≤ P 0) (hr : 0 ≤ P 1)
    (h : P 1 ≤ P 0 * (p.T + 1)) :
    rho p P = P 0 / p.k := by
  rw [rho, abs_of_nonneg hs, abs_of_nonneg hr,
    max_eq_left ((div_le_iff₀ (by linarith [T_ge p])).mpr h)]

lemma rho_smul (a : ℝ) (ha : 0 ≤ a) (P : Plane) : rho p (a • P) = a * rho p P := by
  simp only [rho, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
    mul_div_assoc, ← mul_max_of_nonneg _ _ ha]

lemma target_band (h : P ∈ target p) : P 0 / p.k ∈ band p := by
  obtain ⟨hs, hr, hle⟩ := h.2
  rw [← rho_eq p hs.le (by linarith) (hle.trans (by
    rw [mul_comm (P 0)]
    exact mul_le_mul_of_nonneg_right (by linarith [T_ge p]) hs.le))]
  exact h.1

lemma gain_nonneg : 0 ≤ gain p P :=
  Set.indicator_nonneg (fun _ h =>
    mul_nonneg (mul_nonneg (mul_nonneg p.c_pos.le p.sigma_pos.le) (beta_nonneg p))
      h.2.1.le) _

lemma wall_nonneg : 0 ≤ wall p P := le_max_right _ _

lemma reclaim_nonneg : 0 ≤ reclaim p P := le_max_right _ _

lemma depth_nonneg (P : Plane) : 0 ≤ depth p P :=
  add_nonneg (add_nonneg (wall_nonneg p) (reclaim_nonneg p)) (gain_nonneg p)

lemma reclaim_le : reclaim p P ≤ baseline p P :=
  max_le (sub_le_self _ (le_max_right _ _))
    (mul_nonneg (mul_nonneg p.c_pos.le (kpos p).le) (taper_nonneg p))

private lemma reclaim_pos (h : 0 < reclaim p P) :
    0 < P 0 ∧ P ∈ shell p ∧ reclaim p P ≤ p.c * P 0 - max (P 0 - P 1) 0 := by
  -- Where reclamation is positive, the horizontal coordinate lies in the band.
  have ht := pos_of_mul_pos_right (h.trans_le (reclaim_le p))
    (mul_nonneg p.c_pos.le (kpos p).le)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p ht
  rw [add_zero] at hs₁
  rw [sub_zero] at hs₂
  have ht₀ : 0 < P 0 / p.k := by positivity
  have hs := (div_pos_iff_of_pos_right (kpos p)).mp ht₀
  have hbase : baseline p P ≤ p.c * P 0 := by
    rw [baseline, mul_assoc, mul_comm (p.k : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (kpos p)).mp (hle.trans (p.psi_upper ht₀.le))) p.c_pos.le
  -- Also both reflected walls are small, controlling the vertical coordinate.
  have hx := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  refine ⟨hs, ?_, ?_⟩
  · have hb := hbase.trans (mul_le_of_le_one_left hs.le (c_le p))
    obtain ⟨hlo, hhi⟩ := max_lt_iff.mp (max_lt_iff.mp ((sub_pos.mp hx).trans_le hb)).1
    change rho p P ∈ Set.Icc 1 (q : ℝ)
    rw [rho_eq p hs.le (by linarith only [hlo]) (by linarith only [hhi])]
    exact ⟨hs₁.le, hs₂.le⟩
  · rw [reclaim, max_eq_left hx.le]
    exact sub_le_sub hbase (max_le_max (le_max_left _ _) le_rfl)

lemma reclaim_support : Function.support (reclaim p) ⊆ shell p :=
  fun _ h => (reclaim_pos p (lt_of_le_of_ne (reclaim_nonneg p) (Ne.symm h))).2.1

lemma reclaim_zero (hs : P 0 ≤ 0) : reclaim p P = 0 :=
  le_antisymm (le_of_not_gt fun h => (reclaim_pos p h).1.not_ge hs) (reclaim_nonneg p)

/-! ## Pointwise comparison -/

lemma reclaim_gain_le : reclaim p P + gain p P ≤ major p P := by
  -- Drop the mirror term of the majorant.
  apply le_max_of_le_right
  by_cases ht : P ∈ target p
  · obtain ⟨hs, hr, -⟩ := ht.2
    have hc := mul_nonneg p.c_pos.le hs.le
    have d : max (P 0 - P 1) 0 = 0 := max_eq_right (by linarith)
    have hgain : gain p P ≤ p.c * P 0 := by
      rw [gain, Set.indicator_of_mem ht, mul_assoc p.c]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.c_pos.le
        ((mul_le_of_le_one_left (beta_nonneg p) (sigma_le p)).trans (beta_le p))) hs.le
    apply le_max_of_le_left
    rcases le_or_gt (reclaim p P) 0 with h | h
    · linarith
    · linarith [(reclaim_pos p h).2.2]
  · rw [gain, Set.indicator_of_notMem ht, add_zero]
    rcases le_or_gt (reclaim p P) 0 with h | h
    · exact le_max_of_le_right h
    obtain ⟨hs, -, hb⟩ := reclaim_pos p h
    apply le_max_of_le_left
    linarith [mul_nonneg p.c_pos.le hs.le]

lemma deficit_le (P : Plane) : deficit p P ≤ major p P - (reclaim p P + gain p P) := by
  refine max_le ?_ (sub_nonneg.mpr (reclaim_gain_le p))
  rw [depth, add_assoc, ← sub_sub]
  exact sub_le_sub (le_max_left _ _) le_rfl

/-! ## Pieces for certifying the depth -/

lemma depth_wall (hs : P 0 ≤ 0) : depth p P = wall p P := by
  have ht : P ∉ target p := fun h => h.2.1.not_ge hs
  rw [depth, gain, Set.indicator_of_notMem ht, reclaim_zero p hs, add_zero, add_zero]

private lemma wall_zero (hs : 0 ≤ P 0) : wall p P = 0 :=
  max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.W_pos.le) hs)

lemma depth_baseline (hs : 0 ≤ P 0) (ht : P ∉ target p) : depth p P ≤ baseline p P := by
  rw [depth, gain, Set.indicator_of_notMem ht, wall_zero p hs, add_zero, zero_add]
  exact reclaim_le p

lemma taper_band (hs : P ∈ target p) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ p.eta) :
    taper p a (P 0 / p.k) = p.psi (P 0 / p.k) := by
  obtain ⟨hs₁, hs₂⟩ := target_band p hs
  exact taper_eq p ha (by linarith) (by linarith)

lemma depth_boosted (ht : P ∈ target p) :
    depth p P ≤ p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k) := by
  rw [depth, wall_zero p ht.2.1.le, zero_add]
  calc
    _ ≤ baseline p P + p.c * p.sigma * (p.psi (P 0 / p.k) * p.k) := by
      refine add_le_add (reclaim_le p) ?_
      rw [gain, Set.indicator_of_mem ht, mul_assoc (p.c * _)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.c_pos.le p.sigma_pos.le)
      obtain ⟨hl, hu⟩ := band_subset p (target_band p ht)
      rw [← div_le_iff₀ (kpos p), mul_div_assoc]
      exact p.psi_lower hl hu
    _ = _ := by rw [baseline, taper_band p ht le_rfl p.eta_pos.le]; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
