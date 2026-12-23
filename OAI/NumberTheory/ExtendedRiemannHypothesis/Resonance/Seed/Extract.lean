module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Bank
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.EndpointStable
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.RigidSupport
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Wall
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitMap
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Packet structure of a high seed

Extraction from the last fork. See "Geometry of the last multiplication".
-/

noncomputable section

/-! ## Numerical clock geometry -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

/-- Scale for the seed slope bounds. -/
def seedM := p.B ^ 210

theorem seedM_lower : 1000 * (q : ℝ) ≤ p.seedM := by
  exact (
Classical.byContradiction fun (h : ¬(1000 : ℝ) * (↑q : ℝ) ≤ B p ^ (210 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8259504));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑q : ℝ))) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p14;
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
  let _p29 := Transcendence.Arith.Scl.Pack.atomP _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.full _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.full _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.atomM _p20;
  let _p42 := Transcendence.Arith.Scl.Pack.atomP _p20;
  let _p43 := Transcendence.Arith.Scl.Pack.atomM _p39;
  let _p44 := Transcendence.Arith.Scl.Pack.atomM _p16;
  let _p45 := Transcendence.Arith.Scl.Pack.atomP _p16;
  let _p46 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.full _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p25) _p29
                (Transcendence.Arith.Scl.liftLe true ((100 : ℝ) * (↑q : ℝ)) (B p) (q_bound p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((100 : ℝ) * (↑q : ℝ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p31))
                    (Transcendence.Arith.Scl.Pack.atomM _p32) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p31))
                          (Transcendence.Arith.Scl.Pack.atomP _p33)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p35))
                              (Transcendence.Arith.Scl.Pack.atomM _p36) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p35))
                                    (Transcendence.Arith.Scl.Pack.atomP _p37) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.atomM _p37))
                                  (Transcendence.Arith.Scl.Pack.atomP _p36)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p)))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ)) ((100 : ℝ) * (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                          (Transcendence.Arith.Scl.Pack.atomM _p33))
                        (Transcendence.Arith.Scl.Pack.atomP _p32)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 709749)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p15))
                (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 709749)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p40) (Transcendence.Arith.Scl.Pack.atomP _p39)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 210)
                  (Transcendence.Arith.Scl.Pack.atomM _p28))
                (Transcendence.Arith.Scl.Pack.atomP _p38)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (210 : ℕ) (Eq.refl true)).2.2.1))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 53503)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p23)
                (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 53503)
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
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 4) _p41)
                  (Transcendence.Arith.Scl.Pack.atomM _p19))
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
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
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 2) _p41)
                  (Transcendence.Arith.Scl.Pack.atomM _p18))
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p21)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p42)
                  (Transcendence.Arith.Scl.Pack.atomP _p17))
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125)
                  (Eq.refl true) (Eq.refl true)))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 213759)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p43 _p42
                (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 53503)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4) _p44)
                (Transcendence.Arith.Scl.Pack.atomP _p19)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                  (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 2) _p44)
                (Transcendence.Arith.Scl.Pack.atomP _p18)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p17) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p45)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                  (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 834)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p43)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p45)
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 53503)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p27) _p29
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                    (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                          (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p49))
                        (Transcendence.Arith.Scl.Pack.atomP _p48)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.atomM _p26) (Transcendence.Arith.Scl.Pack.atomM _p22))
                (Transcendence.Arith.Scl.Pack.atomP _p25)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                      (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                      (Eq.refl true)).1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p35))
                      (Transcendence.Arith.Scl.Pack.atomM _p36) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p35))
                            (Transcendence.Arith.Scl.Pack.atomP _p37) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                            (Transcendence.Arith.Scl.Pack.atomM _p37))
                          (Transcendence.Arith.Scl.Pack.atomP _p36)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑q : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p24)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p26)
                    (Transcendence.Arith.Scl.Pack.atomP _p21))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1000 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 1000)
                        (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑q : ℝ) false (nat_lit 1000) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p35))
                        (Transcendence.Arith.Scl.Pack.atomM _p36) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p35))
                              (Transcendence.Arith.Scl.Pack.atomP _p37) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p37))
                            (Transcendence.Arith.Scl.Pack.atomP _p36)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p38) (Transcendence.Arith.Scl.Pack.atomP _p24)
                  (Transcendence.Arith.Scl.liftLt true (B p ^ (210 : ℕ)) ((1000 : ℝ) * (↑q : ℝ))
                    (Transcendence.Arith.Scl.Asym.realNLe ((1000 : ℝ) * (↑q : ℝ)) (B p ^ (210 : ℕ)) h)
                    ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (210 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                          (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p49))
                              (Transcendence.Arith.Scl.Pack.atomP _p48)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (B_ge p)))))))))))
    (Eq.refl true)
)

theorem seedM_le : p.seedM ≤ p.B ^ 2000 := by
  exact (
Classical.byContradiction fun (h : ¬B p ^ (210 : ℕ) ≤ B p ^ (2000 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8862576));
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
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (2000 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))) _p7;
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
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (2000 : ℕ)))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p13)
              (Transcendence.Arith.Scl.Pack.atomP _p11)
              (Transcendence.Arith.Scl.liftLt true (B p ^ (2000 : ℕ)) (B p ^ (210 : ℕ))
                (Transcendence.Arith.Scl.Asym.realNLe (B p ^ (210 : ℕ)) (B p ^ (2000 : ℕ)) h)
                ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (2000 : ℕ) (Eq.refl true)).2.1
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
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 760749)
            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
              (Transcendence.Arith.Scl.Pack.atomP _p23) Transcendence.Arith.Scl.Rules.one_rule)))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 760749)
            (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
              (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomP _p21)
              (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2000) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (2000 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 2000)
                  (Transcendence.Arith.Scl.Pack.atomM _p12))
                (Transcendence.Arith.Scl.Pack.atomP _p13)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (2000 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p11) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 210) _p24)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (210 : ℕ) (Eq.refl true)).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 57279)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p22)
              (Transcendence.Arith.Scl.Pack.atomP _p10)
              (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 57279)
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
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 229119)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p25
                (Transcendence.Arith.Scl.Pack.atomP _p20) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 57279)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p18))
              (Transcendence.Arith.Scl.Pack.atomP _p19)
              (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 894)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p25)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p18))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 57279)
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

theorem seedM_pow_le : p.seedM ^ 10 ≤ p.W := by
  exact (
Classical.byContradiction fun (h : ¬(B p ^ (210 : ℕ)) ^ (10 : ℕ) ≤ B p ^ (5000 : ℕ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7292368));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p0;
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
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ))) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((B p ^ (210 : ℕ)) ^ (10 : ℕ))) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.full _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.tail _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.full _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p14;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.atomP _p13;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p27 := Transcendence.Arith.Scl.Pack.atomM _p23;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
              (Transcendence.Arith.Scl.Rules.L true ((B p ^ (210 : ℕ)) ^ (10 : ℕ)))
              (Transcendence.Arith.Scl.Pack.atomM _p14) (Transcendence.Arith.Scl.Pack.atomP _p12)
              (Transcendence.Arith.Scl.liftLt true (B p ^ (5000 : ℕ)) ((B p ^ (210 : ℕ)) ^ (10 : ℕ))
                (Transcendence.Arith.Scl.Asym.realNLe ((B p ^ (210 : ℕ)) ^ (10 : ℕ)) (B p ^ (5000 : ℕ)) h)
                ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ) (Eq.refl true)).2.1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ)) (B p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p16))
                      (Transcendence.Arith.Scl.Pack.atomM _p17) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p16))
                            (Transcendence.Arith.Scl.Pack.atomP _p18) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p18))
                          (Transcendence.Arith.Scl.Pack.atomP _p17)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true))
                    (B_ge p))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 616249)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p10))
                (Transcendence.Arith.Scl.Pack.atomP _p24) Transcendence.Arith.Scl.Rules.one_rule))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 616249)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p24) (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (Transcendence.Arith.Scl.Rules.L true (B p)))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (5000 : ℕ)))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 5000)
                (Transcendence.Arith.Scl.Pack.atomM _p13))
              (Transcendence.Arith.Scl.Pack.atomP _p14)
              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (5000 : ℕ) (Eq.refl true)).2.2.1))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true ((B p ^ (210 : ℕ)) ^ (10 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p12)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10) (Transcendence.Arith.Scl.Pack.atomP _p11))
                (Transcendence.Arith.Scl.Rules.npowLit true (B p ^ (210 : ℕ)) (10 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 159)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p11) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 210) _p25)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (210 : ℕ) (Eq.refl true)).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 46399)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p22)
              (Transcendence.Arith.Scl.Pack.atomP _p26)
              (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 46399)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p21))
                  (Transcendence.Arith.Scl.Pack.atomM _p20))
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 185599)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p27
                (Transcendence.Arith.Scl.Pack.atomP _p21) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 46399)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p19))
              (Transcendence.Arith.Scl.Pack.atomP _p20)
              (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 724)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p27)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p19))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 46399)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p26) _p25
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p16))
                    (Transcendence.Arith.Scl.Pack.atomM _p17) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p16))
                          (Transcendence.Arith.Scl.Pack.atomP _p18) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p18))
                        (Transcendence.Arith.Scl.Pack.atomP _p17)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))))))
    (Eq.refl true)
)

theorem ratio {u v a : ℝ} (hg : p.g ≤ v - u)
    (h : |(v - a) / (v - u) - 1 / q| ≤ 2 * p.chi) :
    (a - u) / (v - u) ∈ Set.Icc (1 - 2 / (q : ℝ)) (1 - 1 / (2 * q)) := by
  have hsum : (a - u) / (v - u) = 1 - (v - a) / (v - u) := by
    field_simp [(p.g_pos.trans_le hg).ne']
    ring
  rw [hsum]
  rw [abs_le] at h
  rw [Set.mem_Icc]
  exact (
And.intro
  (Classical.byContradiction fun (h_1 : ¬(1 : ℝ) - (2 : ℝ) / (↑q : ℝ) ≤ (1 : ℝ) - (v - a) / (v - u)) ↦
    let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 229616));
    let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹) _p0;
    let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
    let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p2;
    let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p3;
    let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p4;
    let _p6 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))) _p5;
    let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹) _p6;
    let _p8 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p7;
    let _p9 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
        _p8;
    let _p10 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
        _p9;
    let _p11 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
        _p10;
    let _p12 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
        _p11;
    let _p13 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p12;
    let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))) _p13;
    let _p15 := Transcendence.Arith.Scl.Pack.full _p14;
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
    let _p26 := Transcendence.Arith.Scl.Pack.atomP _p25;
    let _p27 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
    let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p27;
    let _p29 := Transcendence.Arith.Scl.Pack.full _p28;
    let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
    let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
    let _p32 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p31;
    let _p33 := Transcendence.Arith.Scl.Pack.full _p32;
    let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
    let _p35 := Transcendence.Arith.Scl.Pack.tail _p25;
    let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
    let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
    let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
    let _p39 := Transcendence.Arith.Scl.Pack.atomP _p36;
    let _p40 := Transcendence.Arith.Scl.Pack.atomM _p36;
    let _p41 := Transcendence.Arith.Scl.Pack.atomM _p21;
    let _p42 := Transcendence.Arith.Scl.Pack.atomM _p16;
    let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
    let _p44 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p43;
    let _p45 := Transcendence.Arith.Scl.Pack.full _p44;
    let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
    let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 48));
    let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons ((v - a) * (v - u)⁻¹) _p47;
    let _p49 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) * (↑q : ℝ)⁻¹) _p48;
    let _p50 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (12 : ℕ))⁻¹ _p49;
    let _p51 := Transcendence.Arith.Scl.Pack.Slots.cons ((2 : ℝ) * (↑q : ℝ)⁻¹) _p50;
    let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons ((v - a) / (v - u) - (1 : ℝ) / (↑q : ℝ)) _p51;
    let _p53 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ)⁻¹ _p52;
    let _p54 := Transcendence.Arith.Scl.Pack.Slots.cons ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹) _p53;
    let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) - (v - a) / (v - u)) _p54;
    let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) - (2 : ℝ) / (↑q : ℝ)) _p55;
    let _p57 := Transcendence.Arith.Scl.Pack.full _p56;
    let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
    let _p59 := Transcendence.Arith.Scl.Pack.tail _p58;
    let _p60 := Transcendence.Arith.Scl.Pack.tail _p59;
    let _p61 := Transcendence.Arith.Scl.Pack.atomP _p60;
    let _p62 := Transcendence.Arith.Scl.Pack.tail _p60;
    let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
    let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
    let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
    let _p66 := Transcendence.Arith.Scl.Pack.tail _p65;
    let _p67 := Transcendence.Arith.Scl.Pack.tail _p66;
    Transcendence.Arith.Scl.Pack.finish
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p23) _p26
                  (Transcendence.Arith.Scl.liftLe true ((100 : ℝ) * (↑q : ℝ)) (B p) (q_bound p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((100 : ℝ) * (↑q : ℝ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p28))
                      (Transcendence.Arith.Scl.Pack.atomM _p29) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p28))
                            (Transcendence.Arith.Scl.Pack.atomP _p30)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                                (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32))
                                      (Transcendence.Arith.Scl.Pack.atomP _p34) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                      (Transcendence.Arith.Scl.Pack.atomM _p34))
                                    (Transcendence.Arith.Scl.Pack.atomP _p33)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p)))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ)) ((100 : ℝ) * (↑q : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                            (Transcendence.Arith.Scl.Pack.atomM _p30))
                          (Transcendence.Arith.Scl.Pack.atomP _p29)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false
                            (nat_lit 100) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 19421)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p14))
                  (Transcendence.Arith.Scl.Pack.atomP _p38) Transcendence.Arith.Scl.Rules.one_rule)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 19421)
                (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p38) _p39
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p22) (Transcendence.Arith.Scl.Pack.atomM _p15)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).1))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 5887)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p40
                  (Transcendence.Arith.Scl.Pack.atomP _p21) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                    (Transcendence.Arith.Scl.Pack.atomP _p35))
                  (Transcendence.Arith.Scl.Pack.atomP _p37) (Transcendence.Arith.Scl.Rules.inv_rules true (↑q : ℝ)).1)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (Transcendence.Arith.Scl.Rules.L true (B p)))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 12)
                    (Transcendence.Arith.Scl.Pack.atomM _p25))
                  (Transcendence.Arith.Scl.Pack.atomP _p15)
                  (Transcendence.Arith.Scl.Rules.npowLit true (B p) (12 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1407)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p20)
                  (Transcendence.Arith.Scl.Pack.atomP _p24)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1407)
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
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 4) _p41)
                    (Transcendence.Arith.Scl.Pack.atomM _p18))
                  (Transcendence.Arith.Scl.Pack.atomP _p20)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2)
                    (nat_lit 625) (Eq.refl true) (Eq.refl true))))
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
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 2) _p41)
                    (Transcendence.Arith.Scl.Pack.atomM _p17))
                  (Transcendence.Arith.Scl.Pack.atomP _p19)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                    (Eq.refl true) (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1407)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4) _p42)
                  (Transcendence.Arith.Scl.Pack.atomP _p18)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 2) _p42)
                  (Transcendence.Arith.Scl.Pack.atomP _p17)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 22)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p40)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p16))
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1407)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p24) _p26
                  (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p44))
                      (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p44))
                            (Transcendence.Arith.Scl.Pack.atomP _p46) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p46))
                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomM _p35) (Transcendence.Arith.Scl.Pack.atomM _p19))
                  (Transcendence.Arith.Scl.Pack.atomP _p23)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                        (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                        (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32))
                              (Transcendence.Arith.Scl.Pack.atomP _p34) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p34))
                            (Transcendence.Arith.Scl.Pack.atomP _p33)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p37)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p22)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p39))
                  (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1) (↑q : ℝ)⁻¹
                    (B p ^ (12 : ℕ))⁻¹
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (↑q : ℝ)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                          (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32))
                                (Transcendence.Arith.Scl.Pack.atomP _p34) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomM _p34))
                              (Transcendence.Arith.Scl.Pack.atomP _p33)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))
                    (Transcendence.Arith.Scl.Pack.concludeLE (↑q : ℝ)⁻¹
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (12 : ℕ))⁻¹) _p61
                      (Transcendence.Arith.Scl.Pack.scaleM (B p ^ (12 : ℕ))⁻¹ (nat_lit 2)
                        (Transcendence.Arith.Scl.Pack.atomM _p64))
                      (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLE ((v - a) / (v - u) - (1 : ℝ) / (↑q : ℝ))
                              ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹) (Transcendence.Arith.Scl.Pack.atomM _p62)
                              (Transcendence.Arith.Scl.Pack.atomP _p59) h.2)
                            (Transcendence.Arith.Scl.Pack.ofLT ((1 : ℝ) - (v - a) / (v - u))
                              ((1 : ℝ) - (2 : ℝ) / (↑q : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p58)
                              (Transcendence.Arith.Scl.Pack.atomP _p57)
                              (Transcendence.Arith.Scl.Asym.realNLe ((1 : ℝ) - (2 : ℝ) / (↑q : ℝ))
                                ((1 : ℝ) - (v - a) / (v - u)) h_1)))
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.add ((v - a) * (v - u)⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.neg ((1 : ℝ) * (↑q : ℝ)⁻¹)))
                              ((v - a) / (v - u) - (1 : ℝ) / (↑q : ℝ))
                              (Transcendence.Arith.Scl.Pack.addM ((v - a) * (v - u)⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.neg ((1 : ℝ) * (↑q : ℝ)⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p66)
                                (Transcendence.Arith.Scl.Pack.negM ((1 : ℝ) * (↑q : ℝ)⁻¹)
                                  (Transcendence.Arith.Scl.Pack.atomP _p65)))
                              (Transcendence.Arith.Scl.Pack.atomP _p62)
                              (Transcendence.Arith.Scl.Rules.sub_rule ((v - a) / (v - u)) ((1 : ℝ) / (↑q : ℝ))))
                            (Transcendence.Arith.Scl.Pack.ofEq ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (12 : ℕ))⁻¹)
                              (Transcendence.Arith.Scl.Pack.atomM _p59)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomP _p64))
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                                (B p ^ (12 : ℕ))⁻¹ false (nat_lit 2) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (12 : ℕ))⁻¹ false (nat_lit 2)
                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ)
                                (Transcendence.Arith.Scl.RealTerm.neg ((v - a) * (v - u)⁻¹)))
                              ((1 : ℝ) - (v - a) / (v - u))
                              (Transcendence.Arith.Scl.Pack.addM (1 : ℝ)
                                (Transcendence.Arith.Scl.RealTerm.neg ((v - a) * (v - u)⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p67)
                                (Transcendence.Arith.Scl.Pack.negM ((v - a) * (v - u)⁻¹)
                                  (Transcendence.Arith.Scl.Pack.atomP _p66)))
                              (Transcendence.Arith.Scl.Pack.atomP _p58)
                              (Transcendence.Arith.Scl.Rules.sub_rule (1 : ℝ) ((v - a) / (v - u))))
                            (Transcendence.Arith.Scl.Pack.ofEq ((1 : ℝ) - (2 : ℝ) / (↑q : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ)
                                (Transcendence.Arith.Scl.RealTerm.neg ((2 : ℝ) * (↑q : ℝ)⁻¹)))
                              (Transcendence.Arith.Scl.Pack.atomM _p57)
                              (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p67)
                                (Transcendence.Arith.Scl.Pack.atomM _p63))
                              (Transcendence.Arith.Scl.Rules.sub_rule (1 : ℝ) ((2 : ℝ) / (↑q : ℝ)))))
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofEq ((1 : ℝ) * (↑q : ℝ)⁻¹) (↑q : ℝ)⁻¹
                              (Transcendence.Arith.Scl.Pack.atomM _p65) _p61
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑q : ℝ)⁻¹) (↑q : ℝ)⁻¹ false
                                (nat_lit 1) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑q : ℝ)⁻¹ false (nat_lit 1)
                                  (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (↑q : ℝ)⁻¹) ((2 : ℝ) * (↑q : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ)⁻¹ (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomM _p60))
                              (Transcendence.Arith.Scl.Pack.atomP _p63)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * (↑q : ℝ)⁻¹) (↑q : ℝ)⁻¹ false
                                (nat_lit 2) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (↑q : ℝ)⁻¹ false (nat_lit 2)
                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))))
                      (Eq.refl true)))))))))
      (Eq.refl true))
  (Classical.byContradiction fun (h_1 : ¬(1 : ℝ) - (v - a) / (v - u) ≤ (1 : ℝ) - (1 : ℝ) / ((2 : ℝ) * (↑q : ℝ))) ↦
    let _p0 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹)
        (Transcendence.Arith.Scl.Pack.nilB (nat_lit 24));
    let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
    let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p1;
    let _p3 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p2;
    let _p4 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (↑q : ℝ))⁻¹) _p3;
    let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (↑q : ℝ))) _p4;
    let _p6 := Transcendence.Arith.Scl.Pack.full _p5;
    let _p7 := Transcendence.Arith.Scl.Pack.tail _p6;
    let _p8 := Transcendence.Arith.Scl.Pack.tail _p7;
    let _p9 := Transcendence.Arith.Scl.Pack.tail _p8;
    let _p10 := Transcendence.Arith.Scl.Pack.tail _p9;
    let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
    let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
    let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p12;
    let _p14 := Transcendence.Arith.Scl.Pack.full _p13;
    let _p15 := Transcendence.Arith.Scl.Pack.tail _p14;
    let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 120));
    let _p17 := Transcendence.Arith.Scl.Pack.Slots.cons ((v - a) * (v - u)⁻¹) _p16;
    let _p18 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) * (↑q : ℝ)⁻¹) _p17;
    let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (B p ^ (12 : ℕ))⁻¹ _p18;
    let _p20 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) * ((2 : ℝ) * (↑q : ℝ))⁻¹) _p19;
    let _p21 := Transcendence.Arith.Scl.Pack.Slots.cons (-((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)) _p20;
    let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons ((v - a) / (v - u) - (1 : ℝ) / (↑q : ℝ)) _p21;
    let _p23 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ)⁻¹ _p22;
    let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹) _p23;
    let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) - (1 : ℝ) / ((2 : ℝ) * (↑q : ℝ))) _p24;
    let _p26 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) - (v - a) / (v - u)) _p25;
    let _p27 := Transcendence.Arith.Scl.Pack.Slots.cons ((2 : ℝ) * (↑q : ℝ))⁻¹ _p26;
    let _p28 := Transcendence.Arith.Scl.Pack.full _p27;
    let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
    let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
    let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
    let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
    let _p33 := Transcendence.Arith.Scl.Pack.atomP _p32;
    let _p34 := Transcendence.Arith.Scl.Pack.tail _p32;
    let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
    let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
    let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
    let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
    let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
    let _p40 := Transcendence.Arith.Scl.Pack.atomP _p37;
    let _p41 := Transcendence.Arith.Scl.Pack.tail _p39;
    let _p42 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
    let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p42;
    let _p44 := Transcendence.Arith.Scl.Pack.full _p43;
    let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
    let _p46 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 228592));
    let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p46;
    let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹) _p47;
    let _p49 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p48;
    let _p50 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p49;
    let _p51 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p50;
    let _p52 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))) _p51;
    let _p53 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹) _p52;
    let _p54 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p53;
    let _p55 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
        _p54;
    let _p56 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
        _p55;
    let _p57 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
        _p56;
    let _p58 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))) _p57;
    let _p59 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
        _p58;
    let _p60 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p59;
    let _p61 := Transcendence.Arith.Scl.Pack.full _p60;
    let _p62 := Transcendence.Arith.Scl.Pack.tail _p61;
    let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
    let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
    let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
    let _p66 := Transcendence.Arith.Scl.Pack.tail _p65;
    let _p67 := Transcendence.Arith.Scl.Pack.tail _p66;
    let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
    let _p69 := Transcendence.Arith.Scl.Pack.tail _p68;
    let _p70 := Transcendence.Arith.Scl.Pack.tail _p69;
    let _p71 := Transcendence.Arith.Scl.Pack.tail _p70;
    let _p72 := Transcendence.Arith.Scl.Pack.tail _p71;
    let _p73 := Transcendence.Arith.Scl.Pack.tail _p72;
    let _p74 := Transcendence.Arith.Scl.Pack.tail _p73;
    let _p75 := Transcendence.Arith.Scl.Pack.atomP _p74;
    let _p76 := Transcendence.Arith.Scl.Pack.atomP _p71;
    let _p77 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
    let _p78 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p77;
    let _p79 := Transcendence.Arith.Scl.Pack.full _p78;
    let _p80 := Transcendence.Arith.Scl.Pack.tail _p79;
    let _p81 := Transcendence.Arith.Scl.Pack.tail _p74;
    let _p82 := Transcendence.Arith.Scl.Pack.atomM _p74;
    let _p83 := Transcendence.Arith.Scl.Pack.atomM _p67;
    let _p84 := Transcendence.Arith.Scl.Pack.atomM _p61;
    Transcendence.Arith.Scl.Pack.finish
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹)
            (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (↑q : ℝ))⁻¹)
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
            (Transcendence.Arith.Scl.Pack.atomM _p11)
            (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p7)
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) (Transcendence.Arith.Scl.Pack.atomP _p10)))
            (Transcendence.Arith.Scl.Rules.compareLt true false false (nat_lit 0) (nat_lit 1) (↑q : ℝ)⁻¹
              ((2 : ℝ) * (↑q : ℝ))⁻¹
              ((Transcendence.Arith.Scl.Rules.inv_rules true (↑q : ℝ)).2.1
                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p13))
                    (Transcendence.Arith.Scl.Pack.atomM _p14) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p13))
                          (Transcendence.Arith.Scl.Pack.atomP _p15) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                        (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p15))
                        (Transcendence.Arith.Scl.Pack.atomP _p14)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                    (Eq.refl true))
                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))
              (Transcendence.Arith.Scl.Pack.concludeLT (↑q : ℝ)⁻¹
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ((2 : ℝ) * (↑q : ℝ))⁻¹) _p33
                (Transcendence.Arith.Scl.Pack.scaleM ((2 : ℝ) * (↑q : ℝ))⁻¹ (nat_lit 2)
                  (Transcendence.Arith.Scl.Pack.atomM _p28))
                (nat_lit 0)
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLE (-((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹))
                          ((v - a) / (v - u) - (1 : ℝ) / (↑q : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p35)
                          (Transcendence.Arith.Scl.Pack.atomP _p34) h.1))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLT ((1 : ℝ) - (1 : ℝ) / ((2 : ℝ) * (↑q : ℝ)))
                          ((1 : ℝ) - (v - a) / (v - u)) (Transcendence.Arith.Scl.Pack.atomM _p30)
                          (Transcendence.Arith.Scl.Pack.atomP _p29)
                          (Transcendence.Arith.Scl.Asym.realNLe ((1 : ℝ) - (v - a) / (v - u))
                            ((1 : ℝ) - (1 : ℝ) / ((2 : ℝ) * (↑q : ℝ))) h_1))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.neg ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹))
                          (-((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹))
                          (Transcendence.Arith.Scl.Pack.negM ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.Pack.atomP _p31))
                          (Transcendence.Arith.Scl.Pack.atomP _p35)
                          (Transcendence.Arith.Scl.Rules.neg_rule ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofEq ((v - a) / (v - u) - (1 : ℝ) / (↑q : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.add ((v - a) * (v - u)⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.neg ((1 : ℝ) * (↑q : ℝ)⁻¹)))
                            (Transcendence.Arith.Scl.Pack.atomM _p34)
                            (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p39)
                              (Transcendence.Arith.Scl.Pack.atomM _p38))
                            (Transcendence.Arith.Scl.Rules.sub_rule ((v - a) / (v - u)) ((1 : ℝ) / (↑q : ℝ)))))
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofEq ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (B p ^ (12 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.Pack.atomM _p31)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p40)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((2 : ℝ) * (B p ^ (12 : ℕ))⁻¹)
                              (B p ^ (12 : ℕ))⁻¹ false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (B p ^ (12 : ℕ))⁻¹ false (nat_lit 2)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ)
                            (Transcendence.Arith.Scl.RealTerm.neg ((1 : ℝ) * ((2 : ℝ) * (↑q : ℝ))⁻¹)))
                          ((1 : ℝ) - (1 : ℝ) / ((2 : ℝ) * (↑q : ℝ)))
                          (Transcendence.Arith.Scl.Pack.addM (1 : ℝ)
                            (Transcendence.Arith.Scl.RealTerm.neg ((1 : ℝ) * ((2 : ℝ) * (↑q : ℝ))⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p41)
                            (Transcendence.Arith.Scl.Pack.negM ((1 : ℝ) * ((2 : ℝ) * (↑q : ℝ))⁻¹)
                              (Transcendence.Arith.Scl.Pack.atomP _p36)))
                          (Transcendence.Arith.Scl.Pack.atomP _p30)
                          (Transcendence.Arith.Scl.Rules.sub_rule (1 : ℝ) ((1 : ℝ) / ((2 : ℝ) * (↑q : ℝ))))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofEq ((1 : ℝ) - (v - a) / (v - u))
                            (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ)
                              (Transcendence.Arith.Scl.RealTerm.neg ((v - a) * (v - u)⁻¹)))
                            (Transcendence.Arith.Scl.Pack.atomM _p29)
                            (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p41)
                              (Transcendence.Arith.Scl.Pack.atomM _p39))
                            (Transcendence.Arith.Scl.Rules.sub_rule (1 : ℝ) ((v - a) / (v - u)))))
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofEqRev (↑q : ℝ)⁻¹ ((1 : ℝ) * (↑q : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.atomP _p38)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (↑q : ℝ)⁻¹) (↑q : ℝ)⁻¹ false
                              (nat_lit 1) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (↑q : ℝ)⁻¹ false (nat_lit 1) (nat_lit 1)
                                Transcendence.Arith.Scl.Rules.Scale.one))))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofEq ((1 : ℝ) * ((2 : ℝ) * (↑q : ℝ))⁻¹) ((2 : ℝ) * (↑q : ℝ))⁻¹
                          (Transcendence.Arith.Scl.Pack.atomM _p36) (Transcendence.Arith.Scl.Pack.atomP _p28)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * ((2 : ℝ) * (↑q : ℝ))⁻¹)
                            ((2 : ℝ) * (↑q : ℝ))⁻¹ false (nat_lit 1) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) ((2 : ℝ) * (↑q : ℝ))⁻¹ false (nat_lit 1)
                              (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (B p ^ (12 : ℕ))⁻¹
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p27)) _p40
                            ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).2.1
                              ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (12 : ℕ) (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ)) (B p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                    (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                        ((10 : ℝ) ^ (4 : ℕ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                                        (Transcendence.Arith.Scl.Pack.atomP _p44)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                          (nat_lit 10000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (B_ge p))))))
                        (Transcendence.Arith.Scl.Pack.ofLT
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (B p ^ (12 : ℕ))⁻¹) (↑q : ℝ)⁻¹
                          (Transcendence.Arith.Scl.Pack.scaleM (B p ^ (12 : ℕ))⁻¹ (nat_lit 8)
                            (Transcendence.Arith.Scl.Pack.atomM _p37))
                          _p33
                          (Transcendence.Arith.Scl.RealTerm.notLe (↑q : ℝ)⁻¹
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (B p ^ (12 : ℕ))⁻¹)
                            (Transcendence.Arith.Scl.revLe
                              (Transcendence.Arith.Scl.RealTerm.le (↑q : ℝ)⁻¹
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (B p ^ (12 : ℕ))⁻¹))
                              (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.RealTerm.add
                                (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                              (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 3)
                                (↑q : ℝ)⁻¹ (B p ^ (12 : ℕ))⁻¹
                                ((Transcendence.Arith.Scl.Rules.inv_rules true (↑q : ℝ)).2.1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                    (↑q : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (2 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p13))
                                      (Transcendence.Arith.Scl.Pack.atomM _p14) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p13))
                                            (Transcendence.Arith.Scl.Pack.atomP _p15)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                            (Transcendence.Arith.Scl.Pack.atomM _p15))
                                          (Transcendence.Arith.Scl.Pack.atomP _p14)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                            (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p)))))
                              (Transcendence.Arith.Scl.Pack.concludeLT
                                (Transcendence.Arith.Scl.RealTerm.add
                                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                                (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹)
                                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p68)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p75))
                                (Transcendence.Arith.Scl.Pack.atomM _p73) (nat_lit 127)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                        (Transcendence.Arith.Scl.Pack.ofLE
                                          (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                                          (Transcendence.Arith.Scl.Rules.L true (B p))
                                          (Transcendence.Arith.Scl.Pack.atomM _p69) _p76
                                          (Transcendence.Arith.Scl.liftLe true ((100 : ℝ) * (↑q : ℝ)) (B p) (q_bound p)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero ((100 : ℝ) * (↑q : ℝ))
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p78))
                                              (Transcendence.Arith.Scl.Pack.atomM _p79) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p78))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p80)
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                          (Transcendence.Arith.Scl.Pack.envOf _p13))
                                                        (Transcendence.Arith.Scl.Pack.atomM _p14) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                              Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                (Transcendence.Arith.Scl.Pack.envOf _p13))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p15)
                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                                                            (2 : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                                              (Transcendence.Arith.Scl.Pack.atomM _p15))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p14)
                                                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ)
                                                              false (nat_lit 2) (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                                        (Eq.refl true))
                                                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p)))))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ))
                                                  ((100 : ℝ) * (↑q : ℝ))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p80))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ))
                                                    (↑q : ℝ) false (nat_lit 100) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false
                                                      (nat_lit 100) (nat_lit 1)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                                              (Eq.refl true)))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 19165)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p60))
                                            (Transcendence.Arith.Scl.Pack.atomP _p81)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 19165)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ)
                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                            (Transcendence.Arith.Scl.Pack.atomM _p81) _p75
                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                              (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                          (Transcendence.Arith.Scl.Pack.ofEq
                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))⁻¹)
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ))))
                                            (Transcendence.Arith.Scl.Pack.atomM _p68)
                                            (Transcendence.Arith.Scl.Pack.atomM _p63)
                                            (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (12 : ℕ))).1))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 5887)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p82
                                            (Transcendence.Arith.Scl.Pack.atomP _p67)
                                            (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.neg
                                              (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)))
                                            (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹)
                                            (Transcendence.Arith.Scl.Pack.negM
                                              (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                                              (Transcendence.Arith.Scl.Pack.atomP _p72))
                                            (Transcendence.Arith.Scl.Pack.atomP _p73)
                                            (Transcendence.Arith.Scl.Rules.inv_rules true (↑q : ℝ)).1))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12)
                                              (Transcendence.Arith.Scl.Rules.L true (B p)))
                                            (Transcendence.Arith.Scl.Rules.L true (B p ^ (12 : ℕ)))
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 12)
                                              (Transcendence.Arith.Scl.Pack.atomM _p71))
                                            (Transcendence.Arith.Scl.Pack.atomP _p63)
                                            (Transcendence.Arith.Scl.Rules.npowLit true (B p) (12 : ℕ)
                                                    (Eq.refl true)).2.2.1)))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1407)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                                            (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                            (Transcendence.Arith.Scl.Pack.atomM _p66)
                                            (Transcendence.Arith.Scl.Pack.atomP _p70)
                                            (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ))
                                              false (nat_lit 10000) (nat_lit 1)
                                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1407)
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
                                                (nat_lit 4) _p83)
                                              (Transcendence.Arith.Scl.Pack.atomM _p64))
                                            (Transcendence.Arith.Scl.Pack.atomP _p66)
                                            (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000)
                                              (nat_lit 4) (nat_lit 2) (nat_lit 625) (Eq.refl true) (Eq.refl true)))))
                                      (Transcendence.Arith.Scl.Pack.sum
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
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                                (nat_lit 2) _p83)
                                              (Transcendence.Arith.Scl.Pack.atomM _p62))
                                            (Transcendence.Arith.Scl.Pack.atomP _p65)
                                            (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2)
                                              (nat_lit 2) (nat_lit 25) (Eq.refl true) (Eq.refl true))))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1407)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                              (nat_lit 4) _p84)
                                            (Transcendence.Arith.Scl.Pack.atomP _p64)
                                            (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4)
                                              (nat_lit 5) (Eq.refl true))))))
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                              (nat_lit 2) _p84)
                                            (Transcendence.Arith.Scl.Pack.atomP _p62)
                                            (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2)
                                              (nat_lit 5) (Eq.refl true))))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 22)
                                          (Transcendence.Arith.Scl.Pack.ofLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p82)
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                              (Transcendence.Arith.Scl.Pack.atomP _p61))
                                            (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256)
                                                (nat_lit 594) (nat_lit 595) (Eq.refl true) (Eq.refl true)).1)))
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1407)
                                          (Transcendence.Arith.Scl.Pack.ofLE
                                            (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                            (Transcendence.Arith.Scl.Rules.L true (B p))
                                            (Transcendence.Arith.Scl.Pack.atomM _p70) _p76
                                            (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                                    ((10 : ℝ) ^ (4 : ℕ))
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ))
                                                      (1 : ℝ) false (nat_lit 10000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ)
                                                        (nat_lit 10) (nat_lit 1)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                                (Eq.refl true)))))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.add
                                              (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                                            (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                                            (Transcendence.Arith.Scl.Pack.addM
                                              (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                                              (Transcendence.Arith.Scl.Pack.atomM _p72)
                                              (Transcendence.Arith.Scl.Pack.atomM _p65))
                                            (Transcendence.Arith.Scl.Pack.atomP _p69)
                                            ((Transcendence.Arith.Scl.Rules.Scale.lift true ((100 : ℝ) * (↑q : ℝ))
                                                  (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false
                                                    (nat_lit 100) (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                                                  (Eq.refl true)).1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (2 : ℝ) (↑q : ℝ)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p13))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p14) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p13))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p15)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                                                      (2 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p15))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p14)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false
                                                        (nat_lit 2) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                                  (Eq.refl true))
                                                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))))))))
                                (Eq.refl true)))))))))
                (Eq.refl true))))
          (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
            (Transcendence.Arith.Scl.Pack.atomM _p10) (Transcendence.Arith.Scl.Pack.atomP _p8)
            (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.ofEqRev
            (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)))
            (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)⁻¹)
            (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
              (Transcendence.Arith.Scl.Pack.atomP _p9))
            (Transcendence.Arith.Scl.Pack.atomP _p11) (Transcendence.Arith.Scl.Rules.inv_rules true (↑q : ℝ)).1)
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (↑q : ℝ))⁻¹)
              (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (↑q : ℝ))))
              (Transcendence.Arith.Scl.Pack.atomM _p7) (Transcendence.Arith.Scl.Pack.atomM _p6)
              (Transcendence.Arith.Scl.Rules.inv_rules true ((2 : ℝ) * (↑q : ℝ))).1)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.L true ((2 : ℝ) * (↑q : ℝ)))
              (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.atomM _p9) (Transcendence.Arith.Scl.Pack.atomM _p8))
              (Transcendence.Arith.Scl.Pack.atomP _p6)
              ((Transcendence.Arith.Scl.Rules.Scale.lift true ((2 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 2)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.left (2 : ℝ) (↑q : ℝ) false (nat_lit 2) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))
                    (Eq.refl true)).1
                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p13))
                    (Transcendence.Arith.Scl.Pack.atomM _p14) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p13))
                          (Transcendence.Arith.Scl.Pack.atomP _p15) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                        (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p15))
                        (Transcendence.Arith.Scl.Pack.atomP _p14)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                    (Eq.refl true))
                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))))))
      (Eq.refl true))
)

variable {p}

namespace Bin

/-- Clock slope interval of a regular bin. -/
def reg.clockSector {i : p.Bin} (hi : i.reg) : ClockSector where
  lo := i.lo
  hi := i.hi
  sep := hi.lo_lt_hi

theorem reg.clockSector_iff {i : p.Bin} (hi : i.reg) {P : Plane} :
    hi.clockSector.interior P ↔ P ∈ i.sector :=
  hi.sector_iff.symm

theorem reg.seedBound {i : p.Bin} (hi : i.reg) :
    hi.clockSector.MBound p.seedM := by
  have hU : p.U ≤ p.seedM := by exact (
Classical.byContradiction fun (h : ¬B p ^ (130 : ℕ) ≤ B p ^ (210 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 51472));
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
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))) _p7;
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
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ)))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p13)
              (Transcendence.Arith.Scl.Pack.atomP _p11)
              (Transcendence.Arith.Scl.liftLt true (B p ^ (210 : ℕ)) (B p ^ (130 : ℕ))
                (Transcendence.Arith.Scl.Asym.realNLe (B p ^ (130 : ℕ)) (B p ^ (210 : ℕ)) h)
                ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (210 : ℕ) (Eq.refl true)).2.1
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
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 4249)
            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
              (Transcendence.Arith.Scl.Pack.atomP _p23) Transcendence.Arith.Scl.Rules.one_rule)))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 4249)
            (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
              (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomP _p21)
              (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 210)
                  (Transcendence.Arith.Scl.Pack.atomM _p12))
                (Transcendence.Arith.Scl.Pack.atomP _p13)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (210 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (130 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p11) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 130) _p24)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (130 : ℕ) (Eq.refl true)).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p22)
              (Transcendence.Arith.Scl.Pack.atomP _p10)
              (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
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
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1279)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p25
                (Transcendence.Arith.Scl.Pack.atomP _p20) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p18))
              (Transcendence.Arith.Scl.Pack.atomP _p19)
              (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 4)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p25)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p18))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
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
  exact ⟨(neg_le_neg hU).trans hi.neg_U_le_lo, hi.hi_le_U.trans hU⟩

/-- A retained triple gives a clock triple. -/
theorem Retain.toClock {x y w : p.Bin} (h : x.Retain y w p.k) (hk : p.k = q) :
    ClockTriple q p.seedM h.regX.clockSector h.regY.clockSector h.regW.clockSector := by
  have hx : x.hi ∈ x.I := ⟨h.regX.lo_lt_hi.le, le_rfl⟩
  have hy : y.lo ∈ y.I := ⟨le_rfl, h.regY.lo_lt_hi.le⟩
  have hg : p.g ≤ y.lo - x.hi := gap h.1 h.2.1 hx hy
  have hlen : p.mesh ≤ (y.lo - x.hi) / (q : ℝ) ^ 2 := by
    exact (
Classical.byContradiction fun (h : ¬mesh p ≤ (lo y - hi x) / (↑q : ℝ) ^ (2 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 538768));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (mesh p)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((lo y - hi x) * ((↑q : ℝ) ^ (2 : ℕ))⁻¹)) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (lo y - hi x)) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑q : ℝ) ^ (2 : ℕ))⁻¹) _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑q : ℝ) ^ (2 : ℕ))) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.full _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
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
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.atomP _p23;
  let _p40 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p41 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.full _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p45 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.full _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.atomM _p34;
  let _p52 := Transcendence.Arith.Scl.Pack.atomM _p49;
  let _p53 := Transcendence.Arith.Scl.Pack.atomM _p31;
  let _p54 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.full _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.tail _p56;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p38) _p39
                (Transcendence.Arith.Scl.liftLe true ((100 : ℝ) * (↑q : ℝ)) (B p) (q_bound p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((100 : ℝ) * (↑q : ℝ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p41))
                    (Transcendence.Arith.Scl.Pack.atomM _p42) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p41))
                          (Transcendence.Arith.Scl.Pack.atomP _p43)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p45))
                              (Transcendence.Arith.Scl.Pack.atomM _p46) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p45))
                                    (Transcendence.Arith.Scl.Pack.atomP _p47) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.atomM _p47))
                                  (Transcendence.Arith.Scl.Pack.atomP _p46)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p)))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ)) ((100 : ℝ) * (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                          (Transcendence.Arith.Scl.Pack.atomM _p43))
                        (Transcendence.Arith.Scl.Pack.atomP _p42)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 41649)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p20))
                (Transcendence.Arith.Scl.Pack.atomP _p50) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 41649)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p50) (Transcendence.Arith.Scl.Pack.atomP _p49)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p29))
                  (Transcendence.Arith.Scl.Pack.atomP _p30)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p28) (Transcendence.Arith.Scl.Pack.atomM _p27)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (250 : ℕ))).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 200) _p39)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (Transcendence.Arith.Scl.Rules.L true (B p)))
                  (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 250)
                    (Transcendence.Arith.Scl.Pack.atomM _p23))
                  (Transcendence.Arith.Scl.Pack.atomP _p27)
                  (Transcendence.Arith.Scl.Rules.npowLit true (B p) (250 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true ((↑q : ℝ) ^ (2 : ℕ))))
                  (Transcendence.Arith.Scl.Rules.L true ((↑q : ℝ) ^ (2 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true ((↑q : ℝ) ^ (2 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p22))
                  (Transcendence.Arith.Scl.Pack.atomP _p24)
                  (Transcendence.Arith.Scl.Rules.inv_rules true ((↑q : ℝ) ^ (2 : ℕ))).1))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true ((↑q : ℝ) ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p22)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p21))
                (Transcendence.Arith.Scl.Rules.npowLit true (↑q : ℝ) (2 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3071)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p36)
                  (Transcendence.Arith.Scl.Pack.atomP _p48)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3071)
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
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 4) _p51)
                    (Transcendence.Arith.Scl.Pack.atomM _p33))
                  (Transcendence.Arith.Scl.Pack.atomP _p36)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2)
                    (nat_lit 625) (Eq.refl true) (Eq.refl true))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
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
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 2) _p51)
                  (Transcendence.Arith.Scl.Pack.atomM _p32))
                (Transcendence.Arith.Scl.Pack.atomP _p35)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 12543)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p52
                (Transcendence.Arith.Scl.Pack.atomP _p34) (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3071)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4) _p53)
                (Transcendence.Arith.Scl.Pack.atomP _p33)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 2) _p53)
                  (Transcendence.Arith.Scl.Pack.atomP _p32)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 48)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p52)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p31))
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3071)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p48) _p39
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (B p) (B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p55))
                    (Transcendence.Arith.Scl.Pack.atomM _p56) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p55))
                          (Transcendence.Arith.Scl.Pack.atomP _p57) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p57))
                        (Transcendence.Arith.Scl.Pack.atomP _p56)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.atomM _p35))
                  (Transcendence.Arith.Scl.Pack.atomP _p38)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                        (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p45))
                        (Transcendence.Arith.Scl.Pack.atomM _p46) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p45))
                              (Transcendence.Arith.Scl.Pack.atomP _p47) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p47))
                            (Transcendence.Arith.Scl.Pack.atomP _p46)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true (lo y - hi x)) (Transcendence.Arith.Scl.Pack.atomM _p30)
                  (Transcendence.Arith.Scl.Pack.atomP _p25)
                  (Transcendence.Arith.Scl.liftLe true (B p ^ (200 : ℕ))⁻¹ (lo y - hi x) hg
                    ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).2.1
                      ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p55))
                            (Transcendence.Arith.Scl.Pack.atomM _p56) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p55))
                                  (Transcendence.Arith.Scl.Pack.atomP _p57) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p57))
                                (Transcendence.Arith.Scl.Pack.atomP _p56)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (B_ge p)))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (mesh p))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (250 : ℕ))⁻¹) (Transcendence.Arith.Scl.Pack.atomM _p37)
                (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.liftLe true (mesh p) (B p ^ (250 : ℕ))⁻¹ (mesh_le p)
                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                    ((lo y - hi x) * ((↑q : ℝ) ^ (2 : ℕ))⁻¹) (mesh p)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (lo y - hi x) ((↑q : ℝ) ^ (2 : ℕ))⁻¹).2.2.2.2.1
                      (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero (B p ^ (200 : ℕ))⁻¹
                        (lo y - hi x)
                        ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).2.2.2.1
                          (Transcendence.Arith.Scl.Rules.powEvenRules (B p) (200 : ℕ)
                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1)
                        hg)
                      ((Transcendence.Arith.Scl.Rules.inv_rules true ((↑q : ℝ) ^ (2 : ℕ))).2.2.2.1
                        (Transcendence.Arith.Scl.Rules.powEvenRules (↑q : ℝ) (2 : ℕ)
                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1))
                    (Transcendence.Arith.Scl.Asym.realNLe (mesh p) ((lo y - hi x) / (↑q : ℝ) ^ (2 : ℕ)) h)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true ((lo y - hi x) * ((↑q : ℝ) ^ (2 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Rules.L true (mesh p)) (Transcendence.Arith.Scl.Pack.atomM _p26)
                  (Transcendence.Arith.Scl.Pack.atomP _p37)
                  (Transcendence.Arith.Scl.liftLt true ((lo y - hi x) * ((↑q : ℝ) ^ (2 : ℕ))⁻¹) (mesh p)
                    (Transcendence.Arith.Scl.Asym.realNLe (mesh p) ((lo y - hi x) / (↑q : ℝ) ^ (2 : ℕ)) h)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (lo y - hi x) ((↑q : ℝ) ^ (2 : ℕ))⁻¹).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (B p ^ (200 : ℕ))⁻¹
                        (lo y - hi x)
                        ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).2.1
                          ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                              (B p)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p55))
                                (Transcendence.Arith.Scl.Pack.atomM _p56) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p55))
                                      (Transcendence.Arith.Scl.Pack.atomP _p57) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p57))
                                    (Transcendence.Arith.Scl.Pack.atomP _p56)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                      (nat_lit 10000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                (Eq.refl true))
                              (B_ge p))))
                        hg)
                      ((Transcendence.Arith.Scl.Rules.inv_rules true ((↑q : ℝ) ^ (2 : ℕ))).2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑q : ℝ) (2 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p45))
                              (Transcendence.Arith.Scl.Pack.atomM _p46) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p45))
                                    (Transcendence.Arith.Scl.Pack.atomP _p47) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.atomM _p47))
                                  (Transcendence.Arith.Scl.Pack.atomP _p46)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p)))))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (lo y - hi x))
                    (Transcendence.Arith.Scl.Rules.L true ((↑q : ℝ) ^ (2 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Rules.L true ((lo y - hi x) * ((↑q : ℝ) ^ (2 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (lo y - hi x))
                    (Transcendence.Arith.Scl.Rules.L true ((↑q : ℝ) ^ (2 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Pack.atomM _p25) (Transcendence.Arith.Scl.Pack.atomM _p24))
                  (Transcendence.Arith.Scl.Pack.atomP _p26)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (lo y - hi x)
                                            ((↑q : ℝ) ^ (2 : ℕ))⁻¹).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (lo y - hi x) ((↑q : ℝ) ^ (2 : ℕ))⁻¹).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (B p ^ (200 : ℕ))⁻¹
                        (lo y - hi x)
                        ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).2.1
                          ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                              (B p)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p55))
                                (Transcendence.Arith.Scl.Pack.atomM _p56) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p55))
                                      (Transcendence.Arith.Scl.Pack.atomP _p57) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                    ((10 : ℝ) ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p57))
                                    (Transcendence.Arith.Scl.Pack.atomP _p56)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                      (nat_lit 10000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                (Eq.refl true))
                              (B_ge p))))
                        hg)
                      ((Transcendence.Arith.Scl.Rules.inv_rules true ((↑q : ℝ) ^ (2 : ℕ))).2.1
                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑q : ℝ) (2 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p45))
                              (Transcendence.Arith.Scl.Pack.atomM _p46) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p45))
                                    (Transcendence.Arith.Scl.Pack.atomP _p47) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                    (Transcendence.Arith.Scl.Pack.atomM _p47))
                                  (Transcendence.Arith.Scl.Pack.atomP _p46)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                    (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (q_ge p))))))))))))))
    (Eq.refl true)
)
  refine ⟨h.regX.seedBound, h.regY.seedBound, h.regW.seedBound, ?_,
    h.regX.length.le.trans hlen, h.regY.length.le.trans hlen, fun a ha ↦ ?_⟩
  · apply le_trans _ hg
    exact (
Classical.byContradiction fun (h : ¬(1 : ℝ) / B p ^ (210 : ℕ) ≤ (B p ^ (200 : ℕ))⁻¹) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 75600));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p)) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))⁻¹) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (B p ^ (210 : ℕ))⁻¹)) _p7;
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
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.full _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.atomP _p21;
  let _p31 := Transcendence.Arith.Scl.Pack.atomM _p28;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
              (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (B p ^ (210 : ℕ))⁻¹))
              (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomP _p17)
              (Transcendence.Arith.Scl.liftLt true (B p ^ (200 : ℕ))⁻¹ ((1 : ℝ) * (B p ^ (210 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Asym.realNLe ((1 : ℝ) / B p ^ (210 : ℕ)) (B p ^ (200 : ℕ))⁻¹ h)
                ((Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).2.1
                  ((Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.1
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
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 4249)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p12))
                (Transcendence.Arith.Scl.Pack.atomP _p29) Transcendence.Arith.Scl.Rules.one_rule))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 4249)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomP _p22))
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (200 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) * (B p ^ (210 : ℕ))⁻¹))
                (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))⁻¹) (Transcendence.Arith.Scl.Pack.atomM _p17)
                (Transcendence.Arith.Scl.Pack.atomP _p20)
                (Transcendence.Arith.Scl.Rules.compareEq true ((1 : ℝ) * (B p ^ (210 : ℕ))⁻¹) (B p ^ (210 : ℕ))⁻¹
                  (Transcendence.Arith.Scl.Rules.Scale.linear ((1 : ℝ) * (B p ^ (210 : ℕ))⁻¹) (B p ^ (210 : ℕ))⁻¹ false
                    (nat_lit 1) (nat_lit 0)
                    (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ) (B p ^ (210 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 1)
                      Transcendence.Arith.Scl.Rules.Scale.one))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (200 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (Transcendence.Arith.Scl.Rules.L true (B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p22) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 200) _p30)
                (Transcendence.Arith.Scl.Rules.npowLit true (B p) (200 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p20) (Transcendence.Arith.Scl.Pack.atomM _p19)
                (Transcendence.Arith.Scl.Rules.inv_rules true (B p ^ (210 : ℕ))).1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (Transcendence.Arith.Scl.Rules.L true (B p)))
              (Transcendence.Arith.Scl.Rules.L true (B p ^ (210 : ℕ)))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (B p)) (nat_lit 210)
                (Transcendence.Arith.Scl.Pack.atomM _p21))
              (Transcendence.Arith.Scl.Pack.atomP _p19)
              (Transcendence.Arith.Scl.Rules.npowLit true (B p) (210 : ℕ) (Eq.refl true)).2.2.1))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p16)
                (Transcendence.Arith.Scl.Pack.atomP _p18)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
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
                  (Eq.refl true) (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1279)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p31
                (Transcendence.Arith.Scl.Pack.atomP _p15) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p13))
                (Transcendence.Arith.Scl.Pack.atomP _p14)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                  (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 4)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p31)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p13))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (B p)) (Transcendence.Arith.Scl.Pack.atomM _p18) _p30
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
                    (Eq.refl true)))))))))
    (Eq.refl true)
)
  · have hr := h.stable hx hy ha
    rw [hk] at hr
    exact ratio p hg hr

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/-! ## Packet certificates -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}

namespace Extract

/-- First factors: at most two per sector (one per branch). -/
abbrev Keys (p : Params q) := Bool × {i : p.Bin // i.reg}

/-- Slope sector for a key. -/
noncomputable def sector (a : Keys p) : ClockSector :=
  a.2.2.clockSector

theorem overlap (P : Plane) :
    Nat.card {a : Keys p // (sector a).interior P} ≤ 2 := by
  let f (a : {a : Keys p // (sector a).interior P}) := a.val.1
  have inj : Function.Injective f := by
    rintro ⟨⟨b, i, hi⟩, hiP⟩ ⟨⟨c, j, hj⟩, hjP⟩ h
    refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
    exact Params.Bin.eq_of_sector (hi.clockSector_iff.mp hiP) (hj.clockSector_iff.mp hjP)
  simpa using Nat.card_le_card_of_injective f inj

/-- Output packets: one per retained triple, per branch. -/
abbrev Triples (p : Params q) :=
  {t : p.Bin × p.Bin × p.Bin // t.1.Retain t.2.1 t.2.2 p.k}

open scoped Classical in
theorem card_le (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    Fintype.card (Keys p) ≤ m ^ C ∧ Fintype.card (Bool × Triples p) ≤ m ^ C := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  constructor
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    exact (
Classical.byContradiction fun (h : ¬(2 : ℕ) * Fintype.card (Params.Bin p) ≤ m ^ C) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16081584));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(m ^ C) : ℝ)) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2000 : ℕ))) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑m : ℝ) ^ C)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (381 : ℕ))) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p)) : ℝ))
      _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.full _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.tail _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Fintype.card (Params.Bin p)) : ℝ) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.full _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.atomP _p23;
  let _p35 := Transcendence.Arith.Scl.Pack.atomM _p29;
  let _p36 := Transcendence.Arith.Scl.Pack.atomP _p27;
  let _p37 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p38 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.full _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p)) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (381 : ℕ)))
                (Transcendence.Arith.Scl.Pack.atomM _p15) (Transcendence.Arith.Scl.Pack.atomP _p17)
                (Transcendence.Arith.Scl.liftLe true (↑(Fintype.card (Params.Bin p)) : ℝ) (Params.B p ^ (381 : ℕ))
                  (Params.card_bin_le p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    (↑(Fintype.card (Params.Bin p)) : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p19))
                    (Transcendence.Arith.Scl.Pack.atomM _p20) (nat_lit 1)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                        (Transcendence.Arith.Scl.Pack.atomP _p21)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)
                          ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (↑(m ^ C) : ℝ)
                            (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)
                            (Transcendence.Arith.Scl.Rules.nat_rules (m ^ C)).1
                            (Transcendence.Arith.Scl.Asym.natNLe ((2 : ℕ) * Fintype.card (Params.Bin p)) (m ^ C) h).1)
                          (Transcendence.Arith.Scl.RealTerm.eqLe (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)
                            ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ) (Fintype.card (Params.Bin p))))))
                      (Transcendence.Arith.Scl.Pack.ofEq ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (↑(Fintype.card (Params.Bin p)) : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p21)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p20))
                        (Transcendence.Arith.Scl.Rules.Scale.linear
                          ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)) (↑(Fintype.card (Params.Bin p)) : ℝ)
                          false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ) (↑(Fintype.card (Params.Bin p)) : ℝ)
                            false (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1376085)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p14))
                (Transcendence.Arith.Scl.Pack.atomP _p33) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1376085)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.atomP _p29)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2000)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2000 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 2000)
                  (Transcendence.Arith.Scl.Pack.atomM _p23))
                (Transcendence.Arith.Scl.Pack.atomP _p24)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2000 : ℕ) (Eq.refl true)).2.2.1))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (381 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p17) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 381) _p34)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (381 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true ((↑m : ℝ) ^ C))
                (Transcendence.Arith.Scl.Rules.L true (↑(m ^ C) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p22)
                (Transcendence.Arith.Scl.Pack.atomP _p32)
                (Transcendence.Arith.Scl.Rules.compareEq true (↑(m ^ C) : ℝ) ((↑m : ℝ) ^ C)
                  (Transcendence.Arith.Scl.Rules.nat_pow m C)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p31) (Transcendence.Arith.Scl.Pack.atomP _p30)
                (Transcendence.Arith.Scl.Rules.compareEq true (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)
                  ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ) (Fintype.card (Params.Bin p))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 103615)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p28)
                (Transcendence.Arith.Scl.Pack.atomP _p16)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 103615)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p27))
                  (Transcendence.Arith.Scl.Pack.atomM _p26))
                (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 414399)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p35 _p36
                (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 103615)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p25))
                (Transcendence.Arith.Scl.Pack.atomP _p26)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1618)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p35)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p25))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 103615)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p16) _p34
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                    (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                          (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p40))
                        (Transcendence.Arith.Scl.Pack.atomP _p39)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p30)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p15) _p36)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                      (↑(Fintype.card (Params.Bin p)) : ℝ) false (nat_lit 2) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ) (↑(Fintype.card (Params.Bin p)) : ℝ)
                        false (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ)))
                      (Eq.refl true)).1
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    (↑(Fintype.card (Params.Bin p)) : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p19))
                    (Transcendence.Arith.Scl.Pack.atomM _p20) (nat_lit 1)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                        (Transcendence.Arith.Scl.Pack.atomP _p21)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)
                          ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (↑(m ^ C) : ℝ)
                            (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)
                            (Transcendence.Arith.Scl.Rules.nat_rules (m ^ C)).1
                            (Transcendence.Arith.Scl.Asym.natNLe ((2 : ℕ) * Fintype.card (Params.Bin p)) (m ^ C) h).1)
                          (Transcendence.Arith.Scl.RealTerm.eqLe (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)
                            ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ) (Fintype.card (Params.Bin p))))))
                      (Transcendence.Arith.Scl.Pack.ofEq ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (↑(Fintype.card (Params.Bin p)) : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p21)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p20))
                        (Transcendence.Arith.Scl.Rules.Scale.linear
                          ((↑(2 : ℕ) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)) (↑(Fintype.card (Params.Bin p)) : ℝ)
                          false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ) (↑(Fintype.card (Params.Bin p)) : ℝ)
                            false (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ))))))
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2000 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true ((↑m : ℝ) ^ C)) (Transcendence.Arith.Scl.Pack.atomM _p24)
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.liftLe true (Params.B p ^ (2000 : ℕ)) ((↑m : ℝ) ^ C) hsize
                  ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2000 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Params.B p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                        (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                              (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                              (Transcendence.Arith.Scl.Pack.atomM _p40))
                            (Transcendence.Arith.Scl.Pack.atomP _p39)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                              (nat_lit 10000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                        (Eq.refl true))
                      (Params.B_ge p))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (↑(m ^ C) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.atomP _p31)
                (Transcendence.Arith.Scl.liftLt true (↑(m ^ C) : ℝ) (↑((2 : ℕ) * Fintype.card (Params.Bin p)) : ℝ)
                  (Transcendence.Arith.Scl.Asym.natNLe ((2 : ℕ) * Fintype.card (Params.Bin p)) (m ^ C) h).1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((↑m : ℝ) ^ C) (↑(m ^ C) : ℝ)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.B p ^ (2000 : ℕ))
                      ((↑m : ℝ) ^ C)
                      ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2000 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                          (Params.B p)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                            (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                  (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p40))
                                (Transcendence.Arith.Scl.Pack.atomP _p39)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Params.B_ge p)))
                      hsize)
                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑(m ^ C) : ℝ) ((↑m : ℝ) ^ C)
                      (Transcendence.Arith.Scl.Rules.nat_pow m C))))))))))
    (Eq.refl true)
)
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [Fintype.card_prod, Fintype.card_prod]
    exact (
Classical.byContradiction
  fun
    (h :
      ¬(2 : ℕ) * (Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) ≤ m ^ C) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8756240));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
      _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(m ^ C) : ℝ)) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        (↑((2 : ℕ) * (Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) : ℝ))
      _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((↑(2 : ℕ) : ℝ) *
          (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)))
      _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ))
      _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2000 : ℕ))) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑m : ℝ) ^ C)) _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (381 : ℕ))) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ)))
      _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p)) : ℝ))
      _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.full _p18;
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
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.atomP _p19;
  let _p37 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((↑(2 : ℕ) : ℝ) *
        (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p38 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ) _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.full _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p42 := Transcendence.Arith.Scl.Pack.atomP _p24;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p44 := Transcendence.Arith.Scl.Pack.atomM _p34;
  let _p45 := Transcendence.Arith.Scl.Pack.atomP _p27;
  let _p46 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.full _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true
                  ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p)) : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p35) (Transcendence.Arith.Scl.Pack.addP _p36 _p36)
                ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Fintype.card (Params.Bin p)) : ℝ)
                                          (↑(Fintype.card (Params.Bin p)) : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.RealTerm.notLe
                    ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                    Transcendence.Arith.Scl.RealTerm.zero
                    (Transcendence.Arith.Scl.revLe
                      (Transcendence.Arith.Scl.RealTerm.le
                        ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                        Transcendence.Arith.Scl.RealTerm.zero)
                      ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                        ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
                      Transcendence.Arith.Scl.RealTerm.zero
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Fintype.card (Params.Bin p)) : ℝ)
                                      ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                                        (↑(Fintype.card (Params.Bin p)) : ℝ))).2.2.2.2.2.1
                        (Transcendence.Arith.Scl.Rules.nat_rules (Fintype.card (Params.Bin p))).1)
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                          (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                        ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                          ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑(Fintype.card (Params.Bin p) *
                                (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                            ℝ)
                          ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                            (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                            (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(2 : ℕ) : ℝ) *
                                  (↑(Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                    ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑((2 : ℕ) *
                                        (Fintype.card (Params.Bin p) *
                                          (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                                    ℝ)
                                  ((↑(2 : ℕ) : ℝ) *
                                    (↑(Fintype.card (Params.Bin p) *
                                          (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                      ℝ))
                                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (↑(m ^ C) : ℝ)
                                    (↑((2 : ℕ) *
                                          (Fintype.card (Params.Bin p) *
                                            (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                                      ℝ)
                                    (Transcendence.Arith.Scl.Rules.nat_rules (m ^ C)).1
                                    (Transcendence.Arith.Scl.Asym.natNLe
                                        ((2 : ℕ) *
                                          (Fintype.card (Params.Bin p) *
                                            (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))
                                        (m ^ C) h).1)
                                  (Transcendence.Arith.Scl.RealTerm.eqLe
                                    (↑((2 : ℕ) *
                                          (Fintype.card (Params.Bin p) *
                                            (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                                      ℝ)
                                    ((↑(2 : ℕ) : ℝ) *
                                      (↑(Fintype.card (Params.Bin p) *
                                            (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                        ℝ))
                                    (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ)
                                      (Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))))))
                              (Transcendence.Arith.Scl.Pack.ofEq
                                ((↑(2 : ℕ) : ℝ) *
                                  (↑(Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                    ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                  (↑(Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                    ℝ))
                                (Transcendence.Arith.Scl.Pack.atomM _p40)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                  (Transcendence.Arith.Scl.Pack.atomP _p39))
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((↑(2 : ℕ) : ℝ) *
                                    (↑(Fintype.card (Params.Bin p) *
                                          (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                      ℝ))
                                  (↑(Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                    ℝ)
                                  false (nat_lit 2) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ)
                                    (↑(Fintype.card (Params.Bin p) *
                                          (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                      ℝ)
                                    false (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.RealTerm.eqLe
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ)
                            ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                              (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card (Params.Bin p))
                              (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))))
                        (Transcendence.Arith.Scl.RealTerm.eqLe
                          ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                            (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                          ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                            ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Fintype.card (Params.Bin p)) : ℝ)
                            (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ)
                            ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                            ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                              (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                            ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                              ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                              ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                                (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ)))
                            (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                              ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                                ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))))
                            (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card (Params.Bin p))
                              (Fintype.card (Params.Bin p)))))))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 728385)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p18))
                (Transcendence.Arith.Scl.Pack.atomP _p41) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 728385)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.atomP _p34)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2000)
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2000 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                    (nat_lit 2000) (Transcendence.Arith.Scl.Pack.atomM _p24))
                  (Transcendence.Arith.Scl.Pack.atomP _p26)
                  (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2000 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 191)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (381 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381)
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                  (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 381) _p42)
                  (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (381 : ℕ) (Eq.refl true)).2.2.1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true ((↑m : ℝ) ^ C))
                (Transcendence.Arith.Scl.Rules.L true (↑(m ^ C) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p22)
                (Transcendence.Arith.Scl.Pack.atomP _p32)
                (Transcendence.Arith.Scl.Rules.compareEq true (↑(m ^ C) : ℝ) ((↑m : ℝ) ^ C)
                  (Transcendence.Arith.Scl.Rules.nat_pow m C))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true
                  (↑((2 : ℕ) *
                        (Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                    ℝ))
                (Transcendence.Arith.Scl.Rules.L true
                  ((↑(2 : ℕ) : ℝ) *
                    (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p31) (Transcendence.Arith.Scl.Pack.atomP _p30)
                (Transcendence.Arith.Scl.Rules.compareEq true
                  (↑((2 : ℕ) *
                        (Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                    ℝ)
                  ((↑(2 : ℕ) : ℝ) *
                    (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ))
                  (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ)
                    (Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true
                  (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true
                  ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                    (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.atomP _p20)
                (Transcendence.Arith.Scl.Rules.compareEq true
                  (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)
                  ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                    (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card (Params.Bin p))
                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true
                    (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p43) (Transcendence.Arith.Scl.Pack.atomP _p35)
                  (Transcendence.Arith.Scl.Rules.compareEq true
                    (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ)
                    ((↑(Fintype.card (Params.Bin p)) : ℝ) * (↑(Fintype.card (Params.Bin p)) : ℝ))
                    (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card (Params.Bin p))
                      (Fintype.card (Params.Bin p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 54847)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p28)
                  (Transcendence.Arith.Scl.Pack.atomP _p33)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 54847)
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
                    (Transcendence.Arith.Scl.Pack.atomM _p27))
                  (Transcendence.Arith.Scl.Pack.atomM _p25))
                (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 219327)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p44 _p45
                (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 54847)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p23))
                (Transcendence.Arith.Scl.Pack.atomP _p25)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 856)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p44)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p23))
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 54847)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p33) _p42
                  (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                      (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                            (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                            (Transcendence.Arith.Scl.Pack.atomM _p49))
                          (Transcendence.Arith.Scl.Pack.atomP _p48)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true
                  ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                    (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true
                    (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p20)
                (Transcendence.Arith.Scl.Pack.addP _p36 (Transcendence.Arith.Scl.Pack.atomP _p43))
                ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Fintype.card (Params.Bin p)) : ℝ)
                                          (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) :
                                            ℝ)).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                    (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)
                    ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                      (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                      (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          ((↑(2 : ℕ) : ℝ) *
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                          (Transcendence.Arith.Scl.Pack.atomP _p40)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            (↑((2 : ℕ) *
                                  (Fintype.card (Params.Bin p) *
                                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                              ℝ)
                            ((↑(2 : ℕ) : ℝ) *
                              (↑(Fintype.card (Params.Bin p) *
                                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                ℝ))
                            (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (↑(m ^ C) : ℝ)
                              (↑((2 : ℕ) *
                                    (Fintype.card (Params.Bin p) *
                                      (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                                ℝ)
                              (Transcendence.Arith.Scl.Rules.nat_rules (m ^ C)).1
                              (Transcendence.Arith.Scl.Asym.natNLe
                                  ((2 : ℕ) *
                                    (Fintype.card (Params.Bin p) *
                                      (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))
                                  (m ^ C) h).1)
                            (Transcendence.Arith.Scl.RealTerm.eqLe
                              (↑((2 : ℕ) *
                                    (Fintype.card (Params.Bin p) *
                                      (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                                ℝ)
                              ((↑(2 : ℕ) : ℝ) *
                                (↑(Fintype.card (Params.Bin p) *
                                      (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                  ℝ))
                              (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ)
                                (Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))))))
                        (Transcendence.Arith.Scl.Pack.ofEq
                          ((↑(2 : ℕ) : ℝ) *
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ))
                          (Transcendence.Arith.Scl.Pack.atomM _p40)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p39))
                          (Transcendence.Arith.Scl.Rules.Scale.linear
                            ((↑(2 : ℕ) : ℝ) *
                              (↑(Fintype.card (Params.Bin p) *
                                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                ℝ))
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ)
                            false (nat_lit 2) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ)
                              (↑(Fintype.card (Params.Bin p) *
                                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                ℝ)
                              false (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ))))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.RealTerm.eqLe
                      (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)
                      ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                        (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                      (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card (Params.Bin p))
                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true
                  ((↑(2 : ℕ) : ℝ) *
                    (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true
                    (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p30)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p29) _p45)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true
                      ((↑(2 : ℕ) : ℝ) *
                        (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                          ℝ))
                      (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)
                      false (nat_lit 2) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ)
                        (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                          ℝ)
                        false (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ)))
                      (Eq.refl true)).1
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    (↑(Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                    (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 1)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(2 : ℕ) : ℝ) *
                          (↑(Fintype.card (Params.Bin p) *
                                (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                            ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                        (Transcendence.Arith.Scl.Pack.atomP _p40)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑((2 : ℕ) *
                                (Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                            ℝ)
                          ((↑(2 : ℕ) : ℝ) *
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ))
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (↑(m ^ C) : ℝ)
                            (↑((2 : ℕ) *
                                  (Fintype.card (Params.Bin p) *
                                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                              ℝ)
                            (Transcendence.Arith.Scl.Rules.nat_rules (m ^ C)).1
                            (Transcendence.Arith.Scl.Asym.natNLe
                                ((2 : ℕ) *
                                  (Fintype.card (Params.Bin p) *
                                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))
                                (m ^ C) h).1)
                          (Transcendence.Arith.Scl.RealTerm.eqLe
                            (↑((2 : ℕ) *
                                  (Fintype.card (Params.Bin p) *
                                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                              ℝ)
                            ((↑(2 : ℕ) : ℝ) *
                              (↑(Fintype.card (Params.Bin p) *
                                    (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ)
                              (Fintype.card (Params.Bin p) *
                                (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))))))
                      (Transcendence.Arith.Scl.Pack.ofEq
                        ((↑(2 : ℕ) : ℝ) *
                          (↑(Fintype.card (Params.Bin p) *
                                (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                            ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                          (↑(Fintype.card (Params.Bin p) *
                                (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                            ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p40)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p39))
                        (Transcendence.Arith.Scl.Rules.Scale.linear
                          ((↑(2 : ℕ) : ℝ) *
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ))
                          (↑(Fintype.card (Params.Bin p) *
                                (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                            ℝ)
                          false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ)
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ)
                            false (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ))))))
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2000 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true ((↑m : ℝ) ^ C)) (Transcendence.Arith.Scl.Pack.atomM _p26)
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.liftLe true (Params.B p ^ (2000 : ℕ)) ((↑m : ℝ) ^ C) hsize
                  ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2000 : ℕ) (Eq.refl true)).2.1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                      (Params.B p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                        (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                              (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                              (Transcendence.Arith.Scl.Pack.atomM _p49))
                            (Transcendence.Arith.Scl.Pack.atomP _p48)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                              (nat_lit 10000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                        (Eq.refl true))
                      (Params.B_ge p))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 191)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card (Params.Bin p)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (381 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p19) (Transcendence.Arith.Scl.Pack.atomP _p21)
                  (Transcendence.Arith.Scl.liftLe true (↑(Fintype.card (Params.Bin p)) : ℝ) (Params.B p ^ (381 : ℕ))
                    (Params.card_bin_le p)
                    (Transcendence.Arith.Scl.RealTerm.notLe (↑(Fintype.card (Params.Bin p)) : ℝ)
                      Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.revLe
                        (Transcendence.Arith.Scl.RealTerm.le (↑(Fintype.card (Params.Bin p)) : ℝ)
                          Transcendence.Arith.Scl.RealTerm.zero)
                        ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                          (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                        Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.skipGuard
                          (Transcendence.Arith.Scl.RealTerm.le (↑(Fintype.card (Params.Bin p)) : ℝ)
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                            (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.le
                            ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                              (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.Rules.mul_rules true (↑(Fintype.card (Params.Bin p)) : ℝ)
                                          (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) :
                                            ℝ)).2.2.2.2.2.2.1
                          (Transcendence.Arith.Scl.Rules.nat_rules
                              (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))).1)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑(Fintype.card (Params.Bin p) *
                                (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                            ℝ)
                          ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                            (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                            (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(2 : ℕ) : ℝ) *
                                  (↑(Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                    ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑((2 : ℕ) *
                                        (Fintype.card (Params.Bin p) *
                                          (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                                    ℝ)
                                  ((↑(2 : ℕ) : ℝ) *
                                    (↑(Fintype.card (Params.Bin p) *
                                          (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                      ℝ))
                                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (↑(m ^ C) : ℝ)
                                    (↑((2 : ℕ) *
                                          (Fintype.card (Params.Bin p) *
                                            (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                                      ℝ)
                                    (Transcendence.Arith.Scl.Rules.nat_rules (m ^ C)).1
                                    (Transcendence.Arith.Scl.Asym.natNLe
                                        ((2 : ℕ) *
                                          (Fintype.card (Params.Bin p) *
                                            (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))
                                        (m ^ C) h).1)
                                  (Transcendence.Arith.Scl.RealTerm.eqLe
                                    (↑((2 : ℕ) *
                                          (Fintype.card (Params.Bin p) *
                                            (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                                      ℝ)
                                    ((↑(2 : ℕ) : ℝ) *
                                      (↑(Fintype.card (Params.Bin p) *
                                            (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                        ℝ))
                                    (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ)
                                      (Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))))))
                              (Transcendence.Arith.Scl.Pack.ofEq
                                ((↑(2 : ℕ) : ℝ) *
                                  (↑(Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                    ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                  (↑(Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                    ℝ))
                                (Transcendence.Arith.Scl.Pack.atomM _p40)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                  (Transcendence.Arith.Scl.Pack.atomP _p39))
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((↑(2 : ℕ) : ℝ) *
                                    (↑(Fintype.card (Params.Bin p) *
                                          (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                      ℝ))
                                  (↑(Fintype.card (Params.Bin p) *
                                        (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                    ℝ)
                                  false (nat_lit 2) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ)
                                    (↑(Fintype.card (Params.Bin p) *
                                          (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                                      ℝ)
                                    false (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.RealTerm.eqLe
                            (↑(Fintype.card (Params.Bin p) *
                                  (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))) :
                              ℝ)
                            ((↑(Fintype.card (Params.Bin p)) : ℝ) *
                              (↑(Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card (Params.Bin p))
                              (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (↑(m ^ C) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true
                    (↑((2 : ℕ) *
                          (Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                      ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.atomP _p31)
                  (Transcendence.Arith.Scl.liftLt true (↑(m ^ C) : ℝ)
                    (↑((2 : ℕ) *
                          (Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p)))) :
                      ℝ)
                    (Transcendence.Arith.Scl.Asym.natNLe
                        ((2 : ℕ) *
                          (Fintype.card (Params.Bin p) * (Fintype.card (Params.Bin p) * Fintype.card (Params.Bin p))))
                        (m ^ C) h).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((↑m : ℝ) ^ C) (↑(m ^ C) : ℝ)
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (Params.B p ^ (2000 : ℕ))
                        ((↑m : ℝ) ^ C)
                        ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2000 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                            (Params.B p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                              (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                    (Transcendence.Arith.Scl.Pack.atomP _p49) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p49))
                                  (Transcendence.Arith.Scl.Pack.atomP _p48)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                    (nat_lit 10000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                              (Eq.refl true))
                            (Params.B_ge p)))
                        hsize)
                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(m ^ C) : ℝ) ((↑m : ℝ) ^ C)
                        (Transcendence.Arith.Scl.Rules.nat_pow m C)))))))))))
    (Eq.refl true)
)

variable {walls : Walls p}

/-- Seed wall bound from the pulse wall bound. -/
theorem wall (walls : Walls p) {i : p.Bin} (hi : i.reg)
    (P : Plane) (hp : ¬ hi.clockSector.interior P) :
    p.seedM ^ 10 * ‖P‖ ≤ (walls.poly i).support P :=
  (mul_le_mul_of_nonneg_right p.seedM_pow_le (norm_nonneg _)).trans
    (walls.wall i P (hp <| hi.clockSector_iff.mpr ·))

section Projection

open Filter

variable {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} {P : Momentum}

/-- In the horizontal strip, a packet passes if rigidly outside its sector. -/
theorem pass (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hh : P.ClockHoriz)
    (hout : ∀ᶠ r in P.rigid, r ∉ i.sector) :
    A.Pass m (t.eval z) P := by
  intro hp
  obtain ⟨r, hsup, hr, hr'⟩ :=
    ((ht.eventually_support_le hz hp).and
      ((Momentum.stable_clockHoriz.eventually hh).and hout)).exists
  have heta : p.eta ≤ 0.9 := by exact (
Classical.byContradiction fun (h : ¬(Params.B p ^ (2 : ℕ))⁻¹ ≤ 0.9) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4096));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true 0.9) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.full _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.tail _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16));
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.full _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.tail _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.full _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.tail _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.full _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.atomP _p5;
  let _p23 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2212));
  let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true 0.9) _p23;
  let _p25 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 10)) _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.full _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 828928));
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 10)) _p29;
  let _p31 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 1)) _p30;
  let _p32 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.full _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.atomM _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 6312));
  let _p39 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 1)) _p38;
  let _p40 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 3) (nat_lit 1)) _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.full _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4264));
  let _p45 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p44;
  let _p46 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 3) (nat_lit 1)) _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.full _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.tail _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 6476));
  let _p51 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p50;
  let _p52 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) _p51;
  let _p53 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.full _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.tail _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.tail _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.tail _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.atomP _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5784));
  let _p60 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p59;
  let _p61 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.full _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 76));
  let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons 0.9 _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.full _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
          (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
            (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)))
            (Transcendence.Arith.Scl.Pack.atomM _p3)
            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p5))
            (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
              (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)))
              (Transcendence.Arith.Scl.Pack.atomP _p10)
              (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p11)))
              (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p11))
                  (Transcendence.Arith.Scl.Pack.atomP _p9)
                  (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomP _p17))
                    (Transcendence.Arith.Scl.Pack.atomM _p16) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                          (Transcendence.Arith.Scl.Pack.atomM _p17) (Transcendence.Arith.Scl.Pack.atomP _p15)
                          (Transcendence.Arith.Scl.chainWW (1 : ℝ)
                            (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ))
                            (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                            (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                              (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                (1 : ℝ)
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                  Transcendence.Arith.Scl.Rules.Scale.logTwo))
                              (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑(Params.k p) : ℝ)
                                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (Params.k p) (Params.k_ge p))
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p19))
                                  (Transcendence.Arith.Scl.Pack.atomM _p20) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                        (Transcendence.Arith.Scl.Pack.atomP _p21)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                        (Transcendence.Arith.Scl.Pack.atomM _p21))
                                      (Transcendence.Arith.Scl.Pack.atomP _p20)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                        (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                  (Eq.refl true))))
                            (Transcendence.Arith.Scl.liftLe true (↑(Params.k p) : ℝ) (Params.B p) (Params.k_le p)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                (↑(Params.k p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p19))
                                  (Transcendence.Arith.Scl.Pack.atomM _p20) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                                        (Transcendence.Arith.Scl.Pack.atomP _p21)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                        (Transcendence.Arith.Scl.Pack.atomM _p21))
                                      (Transcendence.Arith.Scl.Pack.atomP _p20)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                        (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (Params.k p) (Params.k_ge p)))))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                        (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                          (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p15))
                        (Transcendence.Arith.Scl.Pack.atomP _p16)
                        (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2 : ℕ) (Eq.refl true)).2.2.1))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p10) (Transcendence.Arith.Scl.Pack.atomM _p9)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).1))
              (Eq.refl true))))
        (Transcendence.Arith.Scl.Pack.ofLE
          (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 41) (1 : ℝ)))
          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (Transcendence.Arith.Scl.Rules.L true 0.9))
          (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 41) (1 : ℝ))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 41) _p22))
          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p4))
          (Transcendence.Arith.Scl.Pack.concludeLE
            (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 41) (1 : ℝ)))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (Transcendence.Arith.Scl.Rules.L true 0.9))
            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 41) (Transcendence.Arith.Scl.Pack.atomM _p28))
            (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true 0.9) (nat_lit 256)
              (Transcendence.Arith.Scl.Pack.atomM _p27))
            (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 41) (1 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 10)))
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 41) (1 : ℝ))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 41) (Transcendence.Arith.Scl.Pack.atomP _p28)))
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p26))
                (Transcendence.Arith.Scl.Pack.concludeLE
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 41) (1 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 10)))
                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 41) _p37)
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 10)) (nat_lit 256)
                    (Transcendence.Arith.Scl.Pack.atomM _p35))
                  (nat_lit 127)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                      (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) (1 : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 405) _p37)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128) (Transcendence.Arith.Scl.Pack.atomP _p34))
                        (Transcendence.Arith.Scl.Pack.concludeLE
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) (1 : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 405) (Transcendence.Arith.Scl.Pack.atomP _p43))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 1)) (nat_lit 128)
                            (Transcendence.Arith.Scl.Pack.atomM _p42))
                          (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.ofLE
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) (1 : ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 3) (nat_lit 1)))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 405)
                                  (Transcendence.Arith.Scl.Pack.atomM _p43))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                  (Transcendence.Arith.Scl.Pack.atomP _p41))
                                (Transcendence.Arith.Scl.Pack.concludeLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) (1 : ℝ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 3) (nat_lit 1)))
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 405)
                                    (Transcendence.Arith.Scl.Pack.atomP _p49))
                                  (Transcendence.Arith.Scl.Pack.scaleM
                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 3) (nat_lit 1)) (nat_lit 256)
                                    (Transcendence.Arith.Scl.Pack.atomM _p47))
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 404)
                                      (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                        (Transcendence.Arith.Scl.Pack.atomM _p49)
                                        (Transcendence.Arith.Scl.Pack.atomP _p48)
                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                            (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405)
                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 3) (nat_lit 1)))
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 405)
                                        (Transcendence.Arith.Scl.Pack.atomM _p48))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                        (Transcendence.Arith.Scl.Pack.atomP _p47))
                                      (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 3) (nat_lit 256)
                                          (nat_lit 405) (nat_lit 406) (Eq.refl true) (Eq.refl true)).1))
                                  (Eq.refl true))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 3) (nat_lit 1)))
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 1))
                                (Transcendence.Arith.Scl.Pack.scaleM
                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 3) (nat_lit 1)) (nat_lit 2)
                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                (Transcendence.Arith.Scl.Pack.atomP _p42)
                                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 9) (nat_lit 2) (nat_lit 3)
                                  (Eq.refl true)))))
                          (Eq.refl true))))
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 851) (1 : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) (nat_lit 256)
                            (Transcendence.Arith.Scl.Pack.atomM _p33))
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 851) (Transcendence.Arith.Scl.Pack.atomP _p36))
                          (Transcendence.Arith.Scl.Pack.concludeLE
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 851) (1 : ℝ))
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                              (Transcendence.Arith.Scl.Pack.atomP _p55))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 851)
                              (Transcendence.Arith.Scl.Pack.atomM _p57))
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.atomM _p56) _p58
                                  (Transcendence.Arith.Scl.chainWW
                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                    (Transcendence.Arith.Scl.RealTerm.eqLe
                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.Scale.K2 true))
                                    (Transcendence.Arith.Scl.RealTerm.eqLe
                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                        (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (1 : ℝ))
                                  (Transcendence.Arith.Scl.Pack.scaleM
                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 256)
                                    (Transcendence.Arith.Scl.Pack.atomM _p54))
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 595) _p58)
                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (1 : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                      (Transcendence.Arith.Scl.Pack.atomP _p62))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 595)
                                      (Transcendence.Arith.Scl.Pack.atomM _p64))
                                    (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 594)
                                        (Transcendence.Arith.Scl.Pack.ofLE
                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.atomM _p63)
                                          (Transcendence.Arith.Scl.Pack.atomP _p64)
                                          (Transcendence.Arith.Scl.RealTerm.eqLe
                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                              (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                      (Transcendence.Arith.Scl.Pack.ofLE
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595)
                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                        (Transcendence.Arith.Scl.Pack.scaleM
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                          (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomM _p62))
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 595)
                                          (Transcendence.Arith.Scl.Pack.atomP _p63))
                                        (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256)
                                            (nat_lit 594) (nat_lit 595) (Eq.refl true) (Eq.refl true)).2))
                                    (Eq.refl true)))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                                  (Transcendence.Arith.Scl.Pack.ofEq
                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                                    (Transcendence.Arith.Scl.RealTerm.add
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                    (Transcendence.Arith.Scl.Pack.atomM _p55)
                                    (Transcendence.Arith.Scl.Pack.addP
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1)
                                        (Transcendence.Arith.Scl.Pack.atomP _p56))
                                      (Transcendence.Arith.Scl.Pack.atomP _p54))
                                    (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1)
                                      (nat_lit 2) (nat_lit 5) (Eq.refl true) (Eq.refl true))))))
                            (Eq.refl true))))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 32767)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.add
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 1))
                            (Transcendence.Arith.Scl.RealTerm.neg
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 10))
                          (Transcendence.Arith.Scl.Pack.addM
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 1))
                            (Transcendence.Arith.Scl.RealTerm.neg
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                            (Transcendence.Arith.Scl.Pack.atomM _p34)
                            (Transcendence.Arith.Scl.Pack.negM
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                              (Transcendence.Arith.Scl.Pack.atomP _p33)))
                          (Transcendence.Arith.Scl.Pack.atomP _p35)
                          (Transcendence.Arith.Scl.Rules.Scale.Kdiv true (nat_lit 9) (nat_lit 10) (Eq.refl true))))))
                  (Eq.refl true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 9) (nat_lit 10))
                  (Transcendence.Arith.Scl.Rules.L true 0.9) (Transcendence.Arith.Scl.Pack.atomM _p26)
                  (Transcendence.Arith.Scl.Pack.atomP _p27)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true 0.9 false (nat_lit 9) (nat_lit 10)
                    (Transcendence.Arith.Scl.Rules.Scale.decimal (nat_lit 9) (nat_lit 1))))))
            (Eq.refl true))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 470)
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2)) _p22
            Transcendence.Arith.Scl.Rules.one_rule))
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
          (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true 0.9)
            (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹) (Transcendence.Arith.Scl.Pack.atomM _p4)
            (Transcendence.Arith.Scl.Pack.atomP _p3)
            (Transcendence.Arith.Scl.liftLt true 0.9 (Params.B p ^ (2 : ℕ))⁻¹
              (Transcendence.Arith.Scl.Asym.realNLe (Params.B p ^ (2 : ℕ))⁻¹ 0.9 h)
              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero 0.9
                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p66))
                (Transcendence.Arith.Scl.Pack.atomM _p67) (nat_lit 9)
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 8)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p66))
                      (Transcendence.Arith.Scl.Pack.atomP _p68) Transcendence.Arith.Scl.Rules.one_rule))
                  (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (1 : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) 0.9)
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 9) (Transcendence.Arith.Scl.Pack.atomM _p68))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10) (Transcendence.Arith.Scl.Pack.atomP _p67))
                    (Transcendence.Arith.Scl.Rules.Scale.linear 0.9 (1 : ℝ) false (nat_lit 9) (nat_lit 9)
                      (Transcendence.Arith.Scl.Rules.Scale.decimal (nat_lit 9) (nat_lit 1)))))
                (Eq.refl true)))))))
    (Eq.refl true)
)
  exact hr' <| (walls.wall i).sector
    (heta.trans (Momentum.clockHoriz_of.mp hr).1)
    (hsup.trans (by exact (
Classical.byContradiction fun (h : ¬(3 / 4 : ℝ) ≤ Params.B p ^ (4 : ℕ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2856321024));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.full _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.tail _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.atomM _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.full _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2724));
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.full _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.atomM _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 3912));
  let _p22 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p21;
  let _p23 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.full _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5776));
  let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p27;
  let _p29 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.full _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p6;
  let _p34 := Transcendence.Arith.Scl.Pack.atomP _p6;
  let _p35 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 25165836));
  let _p36 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.full _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 22020108));
  let _p42 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.full _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 17825820));
  let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (4 : ℕ)) _p47;
  let _p49 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.full _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.atomP _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
  let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (4 : ℕ)) _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons ((3 : ℝ) * (4 : ℝ)⁻¹) _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.full _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.tail _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p61 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.full _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 67108863)
          (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p7
            (Transcendence.Arith.Scl.Pack.atomP _p4)
            (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
              (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
              (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
              (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑q : ℝ)
                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p9))
                  (Transcendence.Arith.Scl.Pack.atomM _p10) (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
                        (Transcendence.Arith.Scl.Pack.atomP _p11) Transcendence.Arith.Scl.Rules.one_rule))
                    (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                      (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                        (Transcendence.Arith.Scl.Pack.atomM _p11))
                      (Transcendence.Arith.Scl.Pack.atomP _p10)
                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                  (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
          (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425) _p7)
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomP _p5))
            (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425) (Transcendence.Arith.Scl.Pack.atomP _p19))
              (Transcendence.Arith.Scl.Pack.scaleM
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) (nat_lit 64)
                (Transcendence.Arith.Scl.Pack.atomM _p18))
              (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                  (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p20
                    (Transcendence.Arith.Scl.Pack.atomP _p17)
                    (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                      (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                          (1 : ℝ) false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
                      (Transcendence.Arith.Scl.RealTerm.eqGe
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297) _p20)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomP _p16))
                    (Transcendence.Arith.Scl.Pack.concludeLE
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297) (Transcendence.Arith.Scl.Pack.atomP _p26))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) (nat_lit 64)
                        (Transcendence.Arith.Scl.Pack.atomM _p25))
                      (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297)
                              (Transcendence.Arith.Scl.Pack.atomM _p26))
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                              (Transcendence.Arith.Scl.Pack.atomP _p24))
                            (Transcendence.Arith.Scl.Pack.concludeLE
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297)
                                (Transcendence.Arith.Scl.Pack.atomP _p32))
                              (Transcendence.Arith.Scl.Pack.scaleM
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 128)
                                (Transcendence.Arith.Scl.Pack.atomM _p30))
                              (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 593)
                                  (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                    (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.atomP _p31)
                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                        (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                    (nat_lit 594) (Transcendence.Arith.Scl.Pack.atomM _p31))
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                    (Transcendence.Arith.Scl.Pack.atomP _p30))
                                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256)
                                      (nat_lit 594) (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
                              (Eq.refl true))))
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                            (Transcendence.Arith.Scl.Pack.scaleM
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p24))
                            (Transcendence.Arith.Scl.Pack.atomP _p25)
                            (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5)
                              (Eq.refl true)))))
                      (Eq.refl true)))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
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
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p17))
                        (Transcendence.Arith.Scl.Pack.atomM _p16))
                      (Transcendence.Arith.Scl.Pack.atomP _p18)
                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2)
                        (nat_lit 25) (Eq.refl true) (Eq.refl true))))))
              (Eq.refl true)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
          (Transcendence.Arith.Scl.Pack.ofLT
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
              (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4194307) (1 : ℝ))
            (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
              (nat_lit 1048576) (Transcendence.Arith.Scl.Pack.atomM _p33))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4194307) _p34)
            (Transcendence.Arith.Scl.Pack.concludeLT
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4194307) (1 : ℝ))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) (Transcendence.Arith.Scl.Pack.atomP _p40))
              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 4194307) (Transcendence.Arith.Scl.Pack.atomM _p39))
              (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4194307) (1 : ℝ))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                    (nat_lit 1048576) (Transcendence.Arith.Scl.Pack.atomM _p38))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4194307) (Transcendence.Arith.Scl.Pack.atomP _p39))
                  (Transcendence.Arith.Scl.Pack.concludeLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                      (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4194307) (1 : ℝ))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) (Transcendence.Arith.Scl.Pack.atomP _p44))
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 4194307)
                      (Transcendence.Arith.Scl.Pack.atomM _p46))
                    (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262144)
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4194307) (1 : ℝ))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) (nat_lit 262144)
                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4194307)
                          (Transcendence.Arith.Scl.Pack.atomP _p46))
                        (Transcendence.Arith.Scl.Pack.concludeLT
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262144)
                            (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4194307) (1 : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 262144)
                            (Transcendence.Arith.Scl.Pack.atomP _p50))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 4194307)
                            (Transcendence.Arith.Scl.Pack.atomM _p52))
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Params.B p ^ (4 : ℕ)))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                              (Transcendence.Arith.Scl.Pack.scaleM (Params.B p ^ (4 : ℕ)) (nat_lit 4)
                                (Transcendence.Arith.Scl.Pack.atomM _p51))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p53)
                              (Transcendence.Arith.Scl.Pack.concludeLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Params.B p ^ (4 : ℕ)))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomP _p58))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 3)
                                  (Transcendence.Arith.Scl.Pack.atomM _p59))
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLE
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((3 : ℝ) * (4 : ℝ)⁻¹))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM ((3 : ℝ) * (4 : ℝ)⁻¹) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Pack.atomM _p57))
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3)
                                      (Transcendence.Arith.Scl.Pack.atomP _p59))
                                    (Transcendence.Arith.Scl.RealTerm.eqLe
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((3 : ℝ) * (4 : ℝ)⁻¹))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (1 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((3 : ℝ) * (4 : ℝ)⁻¹) (1 : ℝ) false
                                        (nat_lit 3) (nat_lit 3)
                                        (Transcendence.Arith.Scl.Rules.Scale.mul (3 : ℝ) (4 : ℝ)⁻¹ false (nat_lit 3)
                                          (nat_lit 1) false (nat_lit 1) (nat_lit 4)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))
                                          (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                    (Transcendence.Arith.Scl.Pack.ofLT (Params.B p ^ (4 : ℕ)) ((3 : ℝ) * (4 : ℝ)⁻¹)
                                      (Transcendence.Arith.Scl.Pack.atomM _p58)
                                      (Transcendence.Arith.Scl.Pack.atomP _p57)
                                      (Transcendence.Arith.Scl.Asym.realNLe (3 / 4 : ℝ) (Params.B p ^ (4 : ℕ)) h))))
                                (Eq.refl true)))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.ofLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))))
                                (Transcendence.Arith.Scl.RealTerm.add (Params.B p ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                                (Transcendence.Arith.Scl.Pack.scaleM
                                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) (nat_lit 65536)
                                  (Transcendence.Arith.Scl.Pack.atomM _p50))
                                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p51)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p53))
                                ((Transcendence.Arith.Scl.Rules.log_rules true (Params.B p ^ (4 : ℕ))).2.1
                                  (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (4 : ℕ)
                                      (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1))))
                          (Eq.refl true)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 262143)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                            (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                            (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p44))
                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                          (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.2.1)))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p40)
                    (Transcendence.Arith.Scl.Pack.atomP _p38)
                    (Transcendence.Arith.Scl.liftLe true ((100 : ℝ) * (↑q : ℝ)) (Params.B p) (Params.q_bound p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((100 : ℝ) * (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p61))
                        (Transcendence.Arith.Scl.Pack.atomM _p62) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p61))
                              (Transcendence.Arith.Scl.Pack.atomP _p63)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p9))
                                  (Transcendence.Arith.Scl.Pack.atomM _p10) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
                                        (Transcendence.Arith.Scl.Pack.atomP _p11)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                        (Transcendence.Arith.Scl.Pack.atomM _p11))
                                      (Transcendence.Arith.Scl.Pack.atomP _p10)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                        (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ)) ((100 : ℝ) * (↑q : ℝ))
                            (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                              (Transcendence.Arith.Scl.Pack.atomM _p63))
                            (Transcendence.Arith.Scl.Pack.atomP _p62)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false
                              (nat_lit 100) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                        (Eq.refl true))))))
              (Eq.refl true))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 244318015)
            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p3)) _p34
              Transcendence.Arith.Scl.Rules.one_rule))
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 67108863)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
              (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.atomM _p4) (Transcendence.Arith.Scl.Pack.atomM _p5))
              (Transcendence.Arith.Scl.Pack.atomP _p33)
              ((Transcendence.Arith.Scl.Rules.Scale.lift true ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                    (Eq.refl true)).1
                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p9))
                    (Transcendence.Arith.Scl.Pack.atomM _p10) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
                          (Transcendence.Arith.Scl.Pack.atomP _p11) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                        (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p11))
                        (Transcendence.Arith.Scl.Pack.atomP _p10)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                    (Eq.refl true))
                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))))))
    (Eq.refl true)
)))

/-- In particular, packet localization. -/
theorem localize (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hi : i.reg) (hh : P.ClockHoriz)
    (hp : ¬ hi.clockSector.Endpoint P) :
    A.Pass m (t.eval z) P := by
  apply pass ht hz hh
  filter_upwards [Momentum.stable_clockHoriz.eventually hh,
    hi.clockSector.stable_endpoint.not.eventually hp] with r hr hr' hr''
  exact hr' (ClockSector.endpoint_of.mpr
    ⟨Momentum.clockHoriz_of.mp hr, hi.clockSector_iff.mpr hr''⟩)

/-- Projected product rule, for any such splitting. -/
theorem agree (ht : t.Available V)
    {z : p.Bin → Sig n E (𝓞 K)} {x y : Sig n E (𝓞 K)}
    (hs : ∑ i, z i = x * y) (hz : ∀ i, Held V (walls.poly i) (z i))
    {i : p.Bin} (hi : i.reg)
    (j : Fin n) (hp : hi.clockSector.Endpoint P) :
    A.Pass m (t.eval (z i j - x j * y j)) P := by
  classical
  have he : z i j - x j * y j = -(∑ l ∈ Finset.univ.erase i, z l j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), neg_sub, ← Finset.sum_apply, hs]
    rfl
  rw [he, map_neg, map_sum]
  refine SpectralAlgebra.Pass.neg (A.pass_sum (fun l hl ↦ pass ht (hz l j) hp.1 ?_))
  filter_upwards [hi.clockSector.stable_endpoint.eventually hp] with r hr hr'
  exact (Finset.mem_erase.mp hl).1 (Params.Bin.eq_of_sector hr'
    (hi.clockSector_iff.mp (ClockSector.endpoint_of.mp hr).2))

end Projection

open scoped Classical in
/-- Write the output as a sum over triples. -/
theorem out_eq {R : Type} [CommRing R] (g : Branch p n E R) :
    g.out p.k = ∑ a : Triples p, g.w a.val.1 a.val.2.1 a.val.2.2 := by
  let s : Finset (p.Bin × p.Bin × p.Bin) := {a | a.1.Retain a.2.1 a.2.2 p.k}
  refine Eq.trans ?_ (Finset.sum_subtype s (by simp [s]) (fun a ↦ g.w a.1 a.2.1 a.2.2))
  simp only [s, Branch.out, retained, Finset.sum_filter, Fintype.sum_prod_type]

/-- Extraction given packets meeting the splitting conditions.
Here `b : Bool` is the branch. We suppose any minus signs have already
been absorbed into `y` and `w`. -/
theorem of_packets
    (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C)
    (walls : Walls p)
    (g : Bool → Branch p n E (𝓞 K))
    (π : Bool → E → Equiv.Perm (Fin n))
    (hx : ∀ b i, Held V (walls.poly i) ((g b).x i))
    (hy : ∀ b i, Held V (walls.poly i) ((g b).y i))
    (hw : ∀ b i i' i'', Held V (walls.poly i'') ((g b).w i i' i''))
    (hπ : ∀ b, V.center.HoldsOn p.S (π b))
    (hs : ∀ b i i', ∑ i'', (g b).w i i' i'' = (g b).x i * (g b).y i')
    (width_x : ∀ b i j e, WidthLE ((g b).x i j e) (Real.log m ^ C))
    (width_y : ∀ b i j e, WidthLE ((g b).y i j e) (Real.log m ^ C))
    {o : Sig n E (𝓞 K)}
    (heq : o = ∑ b, scramble (π b) ((g b).out p.k)) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V o := by
  classical
  let bank : SeedBank K n E := {
    M := p.seedM
    X := Keys p
    W := Bool × Triples p
    key a := (a.1, ⟨a.2.val.1, a.2.prop.regX⟩)
    Ix := sector
    Iy a := a.2.prop.regY.clockSector
    Iw a := a.2.prop.regW.clockSector
    Ux a := walls.poly a.2.val
    Uy a := walls.poly a.2.val.2.1
    x a := (g a.1).x a.2.val
    y a := (g a.1).y a.2.val.2.1
    w a := (g a.1).w a.2.val.1 a.2.val.2.1 a.2.val.2.2
    perm a := π a.1 }
  refine ⟨bank, {
    M_lower := p.seedM_lower
    M_upper := p.seedM_le.trans hsize
    card_X := (card_le hsize).1
    card_W := (card_le hsize).2
    sectors a := a.2.prop.toClock hk
    ix_bound a := a.2.prop.seedBound
    overlap := overlap
    width_x a := width_x _ _
    width_y a := width_y _ _
    holds_x a := hx _ _
    holds_y a := hy _ _
    x_wall a := wall walls a.2.prop
    y_wall a := wall walls a.2.prop.regY
    perm_pos a := hπ _ _ p.smul_axis_mem_S
    perm_neg a := hπ _ _ p.neg_smul_axis_mem_S
    eq := ?_
    agree t ht a j P hp :=
      agree ht (hs _ _ _) (hw _ _ _) a.2.prop.regW j hp
    localize t ht a j P hh hp :=
      localize ht (hw _ _ _ _ j) a.2.prop.regW hh hp }⟩
  rw [heq]
  dsimp only [bank]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [out_eq]
  funext j e
  simp only [scramble_apply, Finset.sum_apply]

variable {R : Type} [CommRing R]

/-- Fold a minus sign into a branch. -/
def flipY (g : Branch p n E R) : Branch p n E R where
  x := g.x
  y i := -g.y i
  w i j l := -g.w i j l

theorem flipY_out (g : Branch p n E R) :
    (flipY g).out p.k = -g.out p.k := by
  simp [flipY, Branch.out, Finset.sum_neg_distrib]

end Extract

open Extract

/-- There is a raw seed bank for the leading output of the last multiplication. -/
public theorem Fork.Final.seed
    {s : Setup p V n (𝓞 K × 𝓞 K)} {f : Fork p n E (𝓞 K × 𝓞 K)} (hf : f.Final s)
    {H : ℝ} (hfst : BranchNarrow f.fst H) (hsnd : BranchNarrow f.snd H)
    (hwidth : H ≤ Real.log m ^ C) (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V (lead (f.raw s.ctrl p.k)) := by
  let φ := RingHom.fst (𝓞 K) (𝓞 K)
  let F := f.map φ
  rw [show lead = sigMap φ from rfl, ← Fork.map_raw]
  obtain ⟨_, _, _, _, hv⟩ := hf.map φ (V' := V) le_rfl
  -- True = permuted branch, false = subtracted branch.
  let g : Bool → Branch p n E (𝓞 K) := fun b ↦ cond b F.fst (flipY F.snd)
  refine of_packets hk hsize s.walls g (fun b ↦ cond b s.ctrl 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|_) i
    · exact (hv.snd.held_x i).mono le_sup_right
    · exact (hv.fst.held_x i).mono le_sup_right
  · rintro (_|_) i
    · exact ((hv.snd.held_y i).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_y i).mono le_sup_right
  · rintro (_|_) i j l
    · exact ((hv.snd.held_w i j l).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_w i j l).mono le_sup_right
  · rintro (_|_)
    · exact fun z _ ↦ V.center.holds_const z 1
    · exact s.hctrl
  · rintro (_|_) i j
    · change ∑ l, -(f.map φ).snd.w i j l = _ * -_
      rw [Finset.sum_neg_distrib, hv.snd.sum_w, mul_neg]
      rfl
    · exact hv.fst.sum_w _ _
  · rintro (_|_) i j e
    · exact (hsnd.1 i j e).1.mono hwidth
    · exact (hfst.1 i j e).1.mono hwidth
  · rintro (_|_) i j e
    · exact (hsnd.2 i j e).1.neg.mono hwidth
    · exact (hfst.2 i j e).1.mono hwidth
  · rw [Fintype.sum_bool, Fork.raw, sub_eq_add_neg]
    exact congrArg (_ + ·) (flipY_out F.snd).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
