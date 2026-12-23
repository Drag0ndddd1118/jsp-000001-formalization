module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Split
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Zones
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Fraction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Downward slope set for possible shallowness in the first factor. -/
def down (p : Params q) : Set Plane := {P | slope P ≤ -(2 * p.g)}

/-- Upward slope set for possible shallowness in the second factor. -/
def up (p : Params q) : Set Plane := {P | 2 * p.g ≤ slope P}

/-- Region for patching: in the degree i+1 zone, with slope in at least
one retained closed bin. -/
def routed (l : Tangent p p.psi) (i : ℕ) (b c : p.Bin) : Set Plane :=
  {P ∈ l.zone (i + 1) | ∃ w, b.Retain c w (i + 1) ∧ slope P ∈ w.I}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

theorem off_zone (hi : 1 ≤ i) (hz : P ∈ l.zone i) (h : P ∉ b.sector) : P ∈ off b := by
  have : 1 ≤ ‖P‖ :=
    (zone_one hi hz).trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  exact ⟨h, by exact (
Classical.byContradiction fun (h : ¬Params.B p ^ (4 : ℕ) ≤ Params.B p ^ (5000 : ℕ) * ‖P‖) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12330704));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (5000 : ℕ) * ‖P‖)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (5000 : ℕ))) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖P‖) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.full _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.tail _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.tail _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.full _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.atomP _p18;
  let _p31 := Transcendence.Arith.Scl.Pack.atomM _p27;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (5000 : ℕ) * ‖P‖))
              (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p22)
              (Transcendence.Arith.Scl.Pack.atomP _p19)
              (Transcendence.Arith.Scl.liftLt true (Params.B p ^ (5000 : ℕ) * ‖P‖) (Params.B p ^ (4 : ℕ))
                (Transcendence.Arith.Scl.Asym.realNLe (Params.B p ^ (4 : ℕ)) (Params.B p ^ (5000 : ℕ) * ‖P‖) h)
                ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (5000 : ℕ)) ‖P‖).1
                  ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (5000 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Params.B p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p24))
                        (Transcendence.Arith.Scl.Pack.atomM _p25) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p24))
                              (Transcendence.Arith.Scl.Pack.atomP _p26) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                              (Transcendence.Arith.Scl.Pack.atomM _p26))
                            (Transcendence.Arith.Scl.Pack.atomP _p25)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                              (nat_lit 10000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                        (Eq.refl true))
                      (Params.B_ge p)))
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ) ‖P‖
                    Transcendence.Arith.Scl.Rules.one_rule this)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1061649)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p12))
                (Transcendence.Arith.Scl.Pack.atomP _p29) Transcendence.Arith.Scl.Rules.one_rule))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev Transcendence.Arith.Scl.RealTerm.zero
                (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p12))
                (Transcendence.Arith.Scl.Pack.atomP _p28) (Transcendence.Arith.Scl.Rules.log_one_rule true)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1061649)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p19) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p30)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (5000 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 5000)
                  (Transcendence.Arith.Scl.Pack.atomM _p18))
                (Transcendence.Arith.Scl.Pack.atomP _p21)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (5000 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 79935)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p16)
                (Transcendence.Arith.Scl.Pack.atomP _p17)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 79935)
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
                  (Transcendence.Arith.Scl.Pack.atomM _p15))
                (Transcendence.Arith.Scl.Pack.atomM _p14))
              (Transcendence.Arith.Scl.Pack.atomP _p16)
              (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                (Eq.refl true) (Eq.refl true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 319743)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p31
                (Transcendence.Arith.Scl.Pack.atomP _p15) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 79935)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p13))
                (Transcendence.Arith.Scl.Pack.atomP _p14)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                  (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1248)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p31)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p13))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 79935)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p17) _p30
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p24))
                    (Transcendence.Arith.Scl.Pack.atomM _p25) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p24))
                          (Transcendence.Arith.Scl.Pack.atomP _p26) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p26))
                        (Transcendence.Arith.Scl.Pack.atomP _p25)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
                (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p28)
                (Transcendence.Arith.Scl.Pack.atomP _p20)
                (Transcendence.Arith.Scl.liftLe true (1 : ℝ) ‖P‖ this Transcendence.Arith.Scl.Rules.one_rule)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (5000 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (5000 : ℕ) * ‖P‖))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (5000 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p21)
                  (Transcendence.Arith.Scl.Pack.atomM _p20))
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (5000 : ℕ)) ‖P‖).2.2.2.2.2.2.2.2.2.2.1
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (5000 : ℕ)) ‖P‖).1
                    ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (5000 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                        (Params.B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p24))
                          (Transcendence.Arith.Scl.Pack.atomM _p25) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p24))
                                (Transcendence.Arith.Scl.Pack.atomP _p26) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p26))
                              (Transcendence.Arith.Scl.Pack.atomP _p25)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Params.B_ge p)))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ) ‖P‖
                      Transcendence.Arith.Scl.Rules.one_rule this)))))))))
    (Eq.refl true)
)⟩

theorem Ready.sector (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (ho : High p (lift D x) (off b)) :
    l.Tight i (l.rep D i x) (l.zone i ∩ b.sector) :=
  hx.tighten l (ho.restrict fun _ h => off_zone hx.pos h.1 h.2)

private theorem add_routed (hi : 1 ≤ i)
    (hP : P ∈ (l.zone 1 ∩ b.sector) ∩ down p)
    (hQ : Q ∈ (l.zone i ∩ c.sector) ∩ up p) : P + Q ∈ l.routed i b c := by
  rcases hP with ⟨⟨hzP, hsP⟩, hd⟩
  rcases hQ with ⟨⟨hzQ, hsQ⟩, hu⟩
  have hz : P + Q ∈ l.zone (i + 1) := add_comm 1 i ▸ add_mem_zone le_rfl hi hzP hzQ
  have hp := zone_pos le_rfl hzP
  have hq := zone_pos hi hzQ
  have rb := Bin.reg_of_mem hsP hp (zone_slope le_rfl hzP).le
  have rc := Bin.reg_of_mem hsQ hq (zone_slope hi hzQ).le
  have hb := (rb.sector hsP).2
  have hc := (rc.sector hsQ).2
  exact ⟨hz, Bin.exists_retain (Bin.acceptX rb hb hd) (Bin.acceptY rc hc hu)
    hp hq rfl hb hc (zone_ratio (Nat.succ_pos _) hz hzP)⟩

private theorem sector_routed (h : b.Retain c w (i + 1)) :
    l.zone (i + 1) ∩ w.sector ⊆ l.routed i b c :=
  fun _ hp => ⟨hp.1, w, h, (h.regW.sector hp.2).2⟩

private theorem off_routed (h : ¬b.Retain c w (i + 1)) :
    l.routed i b c ⊆ off w := by
  rintro P ⟨hz, w', h', hs⟩
  have hi := Nat.succ_pos i
  refine off_zone hi hz fun hw => ?_
  have e : w = w' := p.fan.unique hw (h'.regW.cover (zone_pos hi hz) hs)
  exact h (e.symm ▸ h')

private theorem pin (hi : 1 ≤ i) (hik : i + 1 ≤ p.k)
    (h : P + Q ∈ l.routed i b c) (hp : P ∉ off b) (hq : Q ∉ off c) :
    P ∈ l.strip 1 ∧ Q ∈ l.strip i := by
  have near {u : p.Bin} {X : Plane} (hx : X ∉ off u) :
      X ∈ u.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4 :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_ge fun h' => hx ⟨hn, h'⟩
  rcases h with ⟨hz, w, hr, hs⟩
  have hi' := Nat.succ_pos i
  obtain ⟨hP, hQ⟩ := hr.pin_of_near hi (near hp) (near hq) rfl
    (zone_pos hi' hz) (zone_upper hi' hik hz) hs
  exact ⟨strip_of_pin hz (by simpa using hP), strip_of_pin hz hQ⟩

variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}

/-- On the routed region, the product of representatives agrees to high
depth with the genuine product. Here the split pieces need off-sector
depth globally (not just within the zone), so we can apply the pin. -/
private theorem product_high
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c)) :
    High p (lift D (x * y) - l.rep D 1 x * l.rep D i y) (l.routed i b c) := by
  rw [map_mul, show lift D x * lift D y - l.rep D 1 x * l.rep D i y =
    l.rem D 1 x * lift D y + l.rep D 1 x * l.rem D i y by
      unfold rem; rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  refine Deep.add
    (((hx.rem_off l hb).union (hx.rem_high l)).mul hc fun P Q h => ?_)
    ((hx.high_off l hb).mul ((hy.rem_off l hc).union (hy.rem_high l)) fun P Q h => ?_)
  · by_cases hp : P ∈ off b
    · exact Or.inl (Or.inl hp)
    by_cases hq : Q ∈ off c
    · exact Or.inr hq
    exact Or.inl (Or.inr (pin hy.pos hik h hp hq).1)
  · by_cases hp : P ∈ off b
    · exact Or.inl hp
    by_cases hq : Q ∈ off c
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (pin hy.pos hik h hp hq).2)

/-- Also on the routed region, retained representatives agree with the
full genuine sum. Discarded packets need no localization, only the
genuine wall and exclusion even at a common boundary. -/
private theorem sum_high
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) :
    High p (lift D (∑ w, z w) - ∑ w ∈ s, l.rep D (i + 1) (z w)) (l.routed i b c) := by
  classical
  rw [map_sum, ← Finset.sum_sdiff (Finset.subset_univ s), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  exact Deep.add
    (Deep.sum fun w h => (hw w).restrict (off_routed fun hr =>
      (Finset.mem_sdiff.mp h).2 ((hs w).mpr hr)))
    (Deep.sum fun w h => ((hz w h).rem_high l).restrict fun _ hp => zone_strip hp.1)

/-- **Filtered multiplication** (t:multiplication). -/
theorem multiply
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
    l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y) := by
  refine Tight.patch (S := l.routed i b c) ?_ ?_
    (fun _ hp => zone_paid (Nat.succ_pos _) hik hp.1) ?_
  · exact Tight.sum fun w h =>
      ((hz w h).sector l (hw w)).enlarge (sector_routed ((hs w).mp h))
  · rw [add_comm i 1]
    exact ((hx.sector l hb).inter hd).mul ((hy.sector l hc).inter hu) fun _ hp _ =>
      add_routed hy.pos hp
  · simpa only [he, sub_sub_sub_cancel_left] using
      (product_high (l := l) hik hx hy hb hc).sub (sum_high hs hz hw)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
