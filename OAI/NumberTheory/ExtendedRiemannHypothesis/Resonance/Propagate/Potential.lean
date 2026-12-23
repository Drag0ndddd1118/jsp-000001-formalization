module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Engine
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Convex potential and probe windows

`potential i` is the target of probe-depth propagation at degree `i`,
as in (t:depth). The target is only on the band (the band of a window
chosen for depth propagation here) where the normalized horizontal
momentum is in a trimmed subinterval of [1,q].

This file sets up the target and proves the numerical properties used
to propagate depth through multiplication, permutations, etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

/-- Use this window for depth propagation. -/
def depthWindow : Window p where
  left := 1 + p.eta / 4
  right := q - p.eta / 4
  left_bound := by exact (
Classical.byContradiction fun (h : ¬(Params.B p ^ (2 : ℕ))⁻¹ ≤ (1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1828));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (1 : ℝ)) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.full _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.tail _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))) _p0;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.full _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.tail _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.tail _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹) _p0;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.full _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.tail _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 3784));
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))) _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.full _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1956));
  let _p23 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.full _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1956));
  let _p29 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p28;
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.full _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2468));
  let _p35 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p34;
  let _p36 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p35;
  let _p37 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.full _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.atomM _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7312));
  let _p44 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p43;
  let _p45 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.full _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.tail _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5776));
  let _p50 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p49;
  let _p51 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.full _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.full _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p60 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.full _p61;
  let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.atomM _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.tail _p63;
  let _p66 := Transcendence.Arith.Scl.Pack.atomP _p65;
  let _p67 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (2 : ℕ))⁻¹ (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p68 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.full _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.tail _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 596));
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.full _p72;
  let _p74 := Transcendence.Arith.Scl.Pack.tail _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.atomP _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 852));
  let _p77 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.full _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.tail _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.tail _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.atomM _p81;
  let _p83 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p84 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (2 : ℕ))⁻¹ _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.full _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.tail _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.tail _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 212));
  let _p90 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (2 : ℕ))⁻¹ _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.full _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.tail _p92;
  let _p94 := Transcendence.Arith.Scl.Pack.tail _p93;
  let _p95 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p90;
  let _p96 := Transcendence.Arith.Scl.Pack.full _p95;
  let _p97 := Transcendence.Arith.Scl.Pack.tail _p96;
  let _p98 := Transcendence.Arith.Scl.Pack.tail _p97;
  let _p99 := Transcendence.Arith.Scl.Pack.atomM _p98;
  let _p100 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 100));
  let _p101 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (2 : ℕ))⁻¹ _p100;
  let _p102 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p101;
  let _p103 := Transcendence.Arith.Scl.Pack.full _p102;
  let _p104 := Transcendence.Arith.Scl.Pack.tail _p103;
  let _p105 := Transcendence.Arith.Scl.Pack.tail _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 52));
  let _p107 := Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) _p106;
  let _p108 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (2 : ℕ))⁻¹ _p107;
  let _p109 := Transcendence.Arith.Scl.Pack.full _p108;
  let _p110 := Transcendence.Arith.Scl.Pack.tail _p109;
  let _p111 := Transcendence.Arith.Scl.Pack.tail _p110;
  let _p112 := Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p107;
  let _p113 := Transcendence.Arith.Scl.Pack.full _p112;
  let _p114 := Transcendence.Arith.Scl.Pack.tail _p113;
  let _p115 := Transcendence.Arith.Scl.Pack.tail _p114;
  let _p116 := Transcendence.Arith.Scl.Pack.atomM _p115;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLT
          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
            (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))
          (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ)))
          (Transcendence.Arith.Scl.Pack.scaleM
            (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))) (nat_lit 16)
            (Transcendence.Arith.Scl.Pack.atomM _p3))
          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425) (Transcendence.Arith.Scl.Pack.atomM _p5))
          (Transcendence.Arith.Scl.Pack.concludeLT
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
              (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))
            (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ)))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p9))
            (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425) (Transcendence.Arith.Scl.Pack.atomP _p10)))
            (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹))
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                  (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p8))
                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425) (Transcendence.Arith.Scl.Pack.atomM _p10))
                (Transcendence.Arith.Scl.Pack.concludeLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ)))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p14))
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425) (Transcendence.Arith.Scl.Pack.atomP _p15)))
                  (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                        (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))))
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                        (Transcendence.Arith.Scl.Pack.atomM _p15))
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p13))
                      (Transcendence.Arith.Scl.Pack.concludeLE
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))))
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425) (Transcendence.Arith.Scl.Pack.atomP _p21))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))) (nat_lit 16)
                          (Transcendence.Arith.Scl.Pack.atomM _p20))
                        (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLE
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                (Transcendence.Arith.Scl.Pack.atomM _p21))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                (Transcendence.Arith.Scl.Pack.atomP _p19))
                              (Transcendence.Arith.Scl.Pack.concludeLE
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                  (Transcendence.Arith.Scl.Pack.atomP _p27))
                                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                                  (nat_lit 32) (Transcendence.Arith.Scl.Pack.atomM _p25))
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLE
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                      (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                      (Transcendence.Arith.Scl.Pack.atomM _p27))
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                      (Transcendence.Arith.Scl.Pack.atomP _p26))
                                    (Transcendence.Arith.Scl.Pack.concludeLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                        (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                        (Transcendence.Arith.Scl.Pack.atomP _p32))
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (nat_lit 32)
                                        (Transcendence.Arith.Scl.Pack.atomM _p33))
                                      (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.ofLE
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1)))
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425)
                                            (Transcendence.Arith.Scl.Pack.atomM _p32))
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                            (Transcendence.Arith.Scl.Pack.atomP _p31))
                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1)))
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425)
                                              (Transcendence.Arith.Scl.Pack.atomP _p41))
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                                              (nat_lit 32) (Transcendence.Arith.Scl.Pack.atomM _p40))
                                            (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                                (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                                  _p42 (Transcendence.Arith.Scl.Pack.atomP _p39)
                                                  (Transcendence.Arith.Scl.chainWW (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                                                        (nat_lit 1) (nat_lit 0)
                                                        Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                        (nat_lit 1))
                                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                      (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297) _p42)
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 32)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p38))
                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32)
                                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p48))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625)
                                                        (nat_lit 1))
                                                      (nat_lit 32) (Transcendence.Arith.Scl.Pack.atomM _p47))
                                                    (nat_lit 3)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                              (nat_lit 1)))
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p48))
                                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                                                            (Transcendence.Arith.Scl.Pack.atomP _p46))
                                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297)
                                                              (1 : ℝ))
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                                (nat_lit 1)))
                                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297)
                                                              (Transcendence.Arith.Scl.Pack.atomP _p54))
                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                                (nat_lit 1))
                                                              (nat_lit 128) (Transcendence.Arith.Scl.Pack.atomM _p52))
                                                            (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 593)
                                                                (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p54)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p53)
                                                                  (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                    (1 : ℝ)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                      (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                                                      Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 5) (nat_lit 1)))
                                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                  (nat_lit 594)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p53))
                                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p52))
                                                                (Transcendence.Arith.Scl.Rules.Scale.enclose true
                                                                    (nat_lit 5) (nat_lit 256) (nat_lit 594)
                                                                    (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
                                                            (Eq.refl true))))
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                              (nat_lit 1)))
                                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625)
                                                            (nat_lit 1))
                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                              (nat_lit 1))
                                                            (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p46))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p47)
                                                          (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625)
                                                            (nat_lit 4) (nat_lit 5) (Eq.refl true)))))
                                                    (Eq.refl true)))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.add
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                          (nat_lit 1)))
                                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000)
                                                      (nat_lit 1))
                                                    (Transcendence.Arith.Scl.Pack.addM
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                          (nat_lit 1)))
                                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625)
                                                        (nat_lit 1))
                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                          (nat_lit 1))
                                                        (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p39))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p38))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p40)
                                                    (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000)
                                                      (nat_lit 4) (nat_lit 2) (nat_lit 625) (Eq.refl true)
                                                      (Eq.refl true))))))
                                            (Eq.refl true)))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                                            (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                            (Transcendence.Arith.Scl.Pack.atomM _p31)
                                            (Transcendence.Arith.Scl.Pack.atomP _p33)
                                            (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ))
                                              false (nat_lit 10000) (nat_lit 1)
                                              (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))
                                      (Eq.refl true)))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                                      (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                                      (Transcendence.Arith.Scl.Pack.atomM _p26)
                                      (Transcendence.Arith.Scl.Pack.atomP _p25)
                                      (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                        (Params.B_ge p)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                                          (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p56))
                                                (Transcendence.Arith.Scl.Pack.atomP _p58)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                              ((10 : ℝ) ^ (4 : ℕ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p58))
                                              (Transcendence.Arith.Scl.Pack.atomP _p57)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ)
                                                false (nat_lit 10000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                                  (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))))))
                                (Eq.refl true))))
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 31)
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                              (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ)))
                              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                                (nat_lit 2) (Transcendence.Arith.Scl.Pack.atomM _p19))
                              (Transcendence.Arith.Scl.Pack.atomP _p20)
                              (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2 : ℕ) (Eq.refl true)).2.2.1)))
                        (Eq.refl true)))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                      (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                        (Transcendence.Arith.Scl.RealTerm.neg
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))))
                        (Transcendence.Arith.Scl.Pack.atomM _p14) (Transcendence.Arith.Scl.Pack.atomM _p13)
                        (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).1)))
                  (Eq.refl true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.atomM _p9) (Transcendence.Arith.Scl.Pack.atomP _p8)
                  (Transcendence.Arith.Scl.liftLt true ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                    (Params.B p ^ (2 : ℕ))⁻¹
                    (Transcendence.Arith.Scl.Asym.realNLe (Params.B p ^ (2 : ℕ))⁻¹
                      ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) h)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p61)) _p64 (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p61)) _p66
                          Transcendence.Arith.Scl.Rules.one_rule)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                            ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p61))
                            (Transcendence.Arith.Scl.Pack.atomP _p62)
                            (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                              ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p68))
                              (Transcendence.Arith.Scl.Pack.atomM _p69) (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                  (Params.B p ^ (2 : ℕ))⁻¹
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p68))
                                  (Transcendence.Arith.Scl.Pack.atomP _p70)
                                  ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).2.2.2.1
                                    (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (2 : ℕ)
                                        (Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1))
                                (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p ^ (2 : ℕ))⁻¹
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Pack.atomM _p70)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                    (Transcendence.Arith.Scl.Pack.atomP _p69))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                                    (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 3)
                                    (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false
                                      (nat_lit 1) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                            ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                            (Transcendence.Arith.Scl.Pack.addM (1 : ℝ) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.atomM _p65) (Transcendence.Arith.Scl.Pack.atomM _p62))
                            (Transcendence.Arith.Scl.Pack.atomP _p63)
                            (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))))
                      (Eq.refl true))))))
            (Eq.refl true)))
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
          (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
            (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2))
            (Transcendence.Arith.Scl.Pack.atomP _p4)
            (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
              Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Rules.log_one_rule true)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 424)
          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p2))
            (Transcendence.Arith.Scl.Pack.atomP _p5) Transcendence.Arith.Scl.Rules.one_rule))
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
          (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (1 : ℝ))
            (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
            (Transcendence.Arith.Scl.Pack.atomM _p4) (Transcendence.Arith.Scl.Pack.atomP _p3)
            (Transcendence.Arith.Scl.Rules.compareLt true false false (nat_lit 0) (nat_lit 0) (1 : ℝ)
              ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) Transcendence.Arith.Scl.Rules.one_rule
              (Transcendence.Arith.Scl.Pack.concludeLT (1 : ℝ) ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) _p75
                (Transcendence.Arith.Scl.Pack.atomM _p73) (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 85) (1 : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 85) (Transcendence.Arith.Scl.Pack.atomM _p74))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomP _p73))
                    (Transcendence.Arith.Scl.Pack.concludeLT
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 85) (1 : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                        ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 85) (Transcendence.Arith.Scl.Pack.atomP _p81))
                      (Transcendence.Arith.Scl.Pack.scaleM ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) (nat_lit 64)
                        (Transcendence.Arith.Scl.Pack.atomM _p80))
                      (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (1 : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 21) _p82)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomP _p79))
                          (Transcendence.Arith.Scl.Pack.concludeLT
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (1 : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 21) (Transcendence.Arith.Scl.Pack.atomP _p88))
                            (Transcendence.Arith.Scl.Pack.scaleM ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) (nat_lit 64)
                              (Transcendence.Arith.Scl.Pack.atomM _p86))
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (1 : ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (2 : ℕ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 21)
                                  (Transcendence.Arith.Scl.Pack.atomM _p88))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                  (Transcendence.Arith.Scl.Pack.atomP _p87))
                                (Transcendence.Arith.Scl.Pack.concludeLT
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (1 : ℝ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (Params.B p ^ (2 : ℕ))⁻¹)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 21)
                                    (Transcendence.Arith.Scl.Pack.atomP _p94))
                                  (Transcendence.Arith.Scl.Pack.scaleM (Params.B p ^ (2 : ℕ))⁻¹ (nat_lit 16)
                                    (Transcendence.Arith.Scl.Pack.atomM _p92))
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (1 : ℝ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                        ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 21)
                                        (Transcendence.Arith.Scl.Pack.atomM _p94))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                        (Transcendence.Arith.Scl.Pack.atomP _p93))
                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) (1 : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                          ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 21)
                                          (Transcendence.Arith.Scl.Pack.atomP _p98))
                                        (Transcendence.Arith.Scl.Pack.scaleM
                                          ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) (nat_lit 16)
                                          (Transcendence.Arith.Scl.Pack.atomM _p97))
                                        (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.ofLT
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (1 : ℝ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                              ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 5) _p99)
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                              (Transcendence.Arith.Scl.Pack.atomP _p96))
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (1 : ℝ))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                                                ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 5)
                                                (Transcendence.Arith.Scl.Pack.atomP _p105))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) (nat_lit 16)
                                                (Transcendence.Arith.Scl.Pack.atomM _p103))
                                              (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                    (Params.B p ^ (2 : ℕ))⁻¹)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 5)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p105))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p104))
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (1 : ℝ))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                      (Params.B p ^ (2 : ℕ))⁻¹)
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 5)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p111))
                                                    (Transcendence.Arith.Scl.Pack.scaleM (Params.B p ^ (2 : ℕ))⁻¹
                                                      (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p109))
                                                    (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (1 : ℝ))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                          ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 5)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p111))
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p110))
                                                        (Transcendence.Arith.Scl.Pack.concludeLT
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (1 : ℝ))
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                            ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))
                                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 5)
                                                            (Transcendence.Arith.Scl.Pack.atomP _p115))
                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                            ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) (nat_lit 4)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p114))
                                                          (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.ofLT (1 : ℝ)
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                                ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                                              _p116
                                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                                                (Transcendence.Arith.Scl.Pack.atomP _p113))
                                                              (Transcendence.Arith.Scl.chainSW (1 : ℝ)
                                                                (Params.B p ^ (2 : ℕ))⁻¹
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                                                (Transcendence.Arith.Scl.chainWS (1 : ℝ)
                                                                  ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                                                                  (Params.B p ^ (2 : ℕ))⁻¹
                                                                  (Transcendence.Arith.Scl.Pack.concludeLE (1 : ℝ)
                                                                    ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) _p66
                                                                    _p64 (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                                        ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                                          (Transcendence.Arith.Scl.Pack.envOf _p61))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p62)
                                                                        (Transcendence.Arith.Scl.Pack.concludeLE
                                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                                          ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                                                                          (Transcendence.Arith.Scl.Pack.zeroP
                                                                            (Transcendence.Arith.Scl.Pack.envOf _p68))
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p69)
                                                                          (nat_lit 3)
                                                                          (Transcendence.Arith.Scl.Pack.sum
                                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                                              (Params.B p ^ (2 : ℕ))⁻¹
                                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                                (Transcendence.Arith.Scl.Pack.envOf
                                                                                  _p68))
                                                                              (Transcendence.Arith.Scl.Pack.atomP _p70)
                                                                              ((Transcendence.Arith.Scl.Rules.inv_rules
                                                                                          true
                                                                                          (Params.B p ^
                                                                                            (2 : ℕ))).2.2.2.1
                                                                                (Transcendence.Arith.Scl.Rules.powEvenRules
                                                                                    (Params.B p) (2 : ℕ)
                                                                                    (Transcendence.Arith.Scl.Rules.powEven
                                                                                      (nat_lit 1))).1))
                                                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                              (Params.B p ^ (2 : ℕ))⁻¹
                                                                              (Transcendence.Arith.Scl.RealTerm.scale
                                                                                (nat_lit 4)
                                                                                ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                                                              (Transcendence.Arith.Scl.Pack.atomM _p70)
                                                                              (Transcendence.Arith.Scl.Pack.scaleP
                                                                                (nat_lit 4)
                                                                                (Transcendence.Arith.Scl.Pack.atomP
                                                                                  _p69))
                                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                                ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                                                                                (Params.B p ^ (2 : ℕ))⁻¹ false
                                                                                (nat_lit 1) (nat_lit 3)
                                                                                (Transcendence.Arith.Scl.Rules.Scale.right
                                                                                  (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹
                                                                                  false (nat_lit 1) (nat_lit 4)
                                                                                  (Transcendence.Arith.Scl.Rules.Scale.inv
                                                                                    (4 : ℝ) false (nat_lit 4)
                                                                                    (nat_lit 1)
                                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                                      (nat_lit 4)))))))
                                                                          (Eq.refl true)))
                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                        (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ)
                                                                          ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                                                        ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                                                                        (Transcendence.Arith.Scl.Pack.addM (1 : ℝ)
                                                                          ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p65)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p62))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p63)
                                                                        (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ)
                                                                          ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)))))
                                                                    (Eq.refl true))
                                                                  (Transcendence.Arith.Scl.Asym.realNLe
                                                                    (Params.B p ^ (2 : ℕ))⁻¹
                                                                    ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) h))
                                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                                                  (Params.B p ^ (2 : ℕ))⁻¹
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                                                                    (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1)
                                                                    (nat_lit 3)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.right
                                                                      (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false
                                                                      (nat_lit 1) (nat_lit 4)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ)
                                                                        false (nat_lit 4) (nat_lit 1)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (nat_lit 4))))))))
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ)
                                                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                                                ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.addM (1 : ℝ)
                                                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p116
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p113))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p114)
                                                                (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ)
                                                                  ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))))
                                                          (Eq.refl true)))
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                                                          (Params.B p ^ (2 : ℕ))⁻¹
                                                          (Transcendence.Arith.Scl.Pack.atomM _p110)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p109)
                                                          (Transcendence.Arith.Scl.Asym.realNLe (Params.B p ^ (2 : ℕ))⁻¹
                                                            ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) h))))
                                                    (Eq.refl true)))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p ^ (2 : ℕ))⁻¹
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                      ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p104)
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p103))
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                      ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) (Params.B p ^ (2 : ℕ))⁻¹
                                                      false (nat_lit 1) (nat_lit 3)
                                                      (Transcendence.Arith.Scl.Rules.Scale.right
                                                        (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                                                        (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false
                                                          (nat_lit 4) (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))))))
                                              (Eq.refl true)))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ)
                                                ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                              ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                                              (Transcendence.Arith.Scl.Pack.addM (1 : ℝ)
                                                ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p99
                                                (Transcendence.Arith.Scl.Pack.atomM _p96))
                                              (Transcendence.Arith.Scl.Pack.atomP _p97)
                                              (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ)
                                                ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))))
                                        (Eq.refl true)))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                      (Transcendence.Arith.Scl.Pack.ofLT ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                                        (Params.B p ^ (2 : ℕ))⁻¹ (Transcendence.Arith.Scl.Pack.atomM _p93)
                                        (Transcendence.Arith.Scl.Pack.atomP _p92)
                                        (Transcendence.Arith.Scl.Asym.realNLe (Params.B p ^ (2 : ℕ))⁻¹
                                          ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) h))))
                                  (Eq.refl true)))
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p ^ (2 : ℕ))⁻¹
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Pack.atomM _p87)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                    (Transcendence.Arith.Scl.Pack.atomP _p86))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                                    (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 3)
                                    (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false
                                      (nat_lit 1) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))))))
                            (Eq.refl true)))
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                            ((1 : ℝ) + (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))
                            (Transcendence.Arith.Scl.Pack.addM (1 : ℝ) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) _p82
                              (Transcendence.Arith.Scl.Pack.atomM _p79))
                            (Transcendence.Arith.Scl.Pack.atomP _p80)
                            (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ))))))
                      (Eq.refl true)))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 20)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p72)) _p75
                      Transcendence.Arith.Scl.Rules.one_rule)))
                (Eq.refl true)))))))
    (Eq.refl true)
)
  right_bound := sub_le_self _ (by have := p.eta_pos; positivity)

/-- Band after trimming contains [1+η/2, q-η/2] at the heights reached. -/
lemma depthWindow_trims {h : ℕ} (hh : h ≤ 4 * p.k) :
    Set.Icc (1 + p.eta / 2) (q - p.eta / 2) ⊆ (depthWindow p).trims h := by
  have hloss : h * (p.B ^ 8)⁻¹ ≤ p.eta / 4 := by exact (
Classical.byContradiction fun (h_1 : ¬(↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹ ≤ (Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 51408));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹))
      _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑h : ℝ)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))⁻¹) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ)) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.k p) : ℝ)) _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.k p) : ℝ))) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.full _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.atomP _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.full _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.atomP _p41;
  let _p46 := Transcendence.Arith.Scl.Pack.atomP _p39;
  let _p47 := Transcendence.Arith.Scl.Pack.atomM _p40;
  let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p49 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.full _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p53 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (2 : ℕ))⁻¹ _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.full _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.tail _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.atomM _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.atomP _p54;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p23) _p26
                (Transcendence.Arith.Scl.liftLe true (↑(Params.k p) : ℝ) (Params.B p) (Params.k_le p)
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑(Params.k p) : ℝ)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p28))
                      (Transcendence.Arith.Scl.Pack.atomM _p29) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p28))
                            (Transcendence.Arith.Scl.Pack.atomP _p30) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                            (Transcendence.Arith.Scl.Pack.atomM _p30))
                          (Transcendence.Arith.Scl.Pack.atomP _p29)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (Params.k p) (Params.k_ge p))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3993)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19))
                (Transcendence.Arith.Scl.Pack.atomP _p44) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3993)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p44) (Transcendence.Arith.Scl.Pack.atomP _p40)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.k p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.k p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p22) (Transcendence.Arith.Scl.Pack.atomP _p20)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * Params.k p) : ℝ)
                    ((↑(4 : ℕ) : ℝ) * (↑(Params.k p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.k p)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p32))
                  (Transcendence.Arith.Scl.Pack.atomP _p33)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p34) (Transcendence.Arith.Scl.Pack.atomM _p31)
                (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (8 : ℕ))).1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p26)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2 : ℕ) (Eq.refl true)).2.2.1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 8)
                  (Transcendence.Arith.Scl.Pack.atomM _p25))
                (Transcendence.Arith.Scl.Pack.atomP _p31)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (8 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p43)
                  (Transcendence.Arith.Scl.Pack.atomP _p24)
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
                      (Transcendence.Arith.Scl.Pack.atomM _p39))
                    (Transcendence.Arith.Scl.Pack.atomM _p38))
                  (Transcendence.Arith.Scl.Pack.atomP _p43)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2)
                    (nat_lit 625) (Eq.refl true) (Eq.refl true))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                  _p45)
                (Transcendence.Arith.Scl.Pack.atomP _p42) (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 4))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p46)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2) (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1023)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p47 _p46
                (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p37))
                  (Transcendence.Arith.Scl.Pack.atomP _p38)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 4)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p47)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p37))
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 319)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p24) _p26
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p49))
                    (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p49))
                          (Transcendence.Arith.Scl.Pack.atomP _p51) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p51))
                        (Transcendence.Arith.Scl.Pack.atomP _p50)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.k p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p20)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p23) _p45)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((↑(4 : ℕ) : ℝ) * (↑(Params.k p) : ℝ))
                        (↑(Params.k p) : ℝ) false (nat_lit 4) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.k p) : ℝ) false (nat_lit 4)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑(Params.k p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p28))
                        (Transcendence.Arith.Scl.Pack.atomM _p29) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p28))
                              (Transcendence.Arith.Scl.Pack.atomP _p30) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p30))
                            (Transcendence.Arith.Scl.Pack.atomP _p29)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (Params.k p) (Params.k_ge p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4)))
                  (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (2 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
                    (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.atomM _p42))
                  (Transcendence.Arith.Scl.Pack.atomP _p21)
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
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p49))
                            (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p49))
                                  (Transcendence.Arith.Scl.Pack.atomP _p51) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p51))
                                (Transcendence.Arith.Scl.Pack.atomP _p50)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                  (nat_lit 10000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Params.B_ge p)))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑h : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (8 : ℕ))⁻¹))
                (Transcendence.Arith.Scl.Pack.atomM _p36)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p35)
                  (Transcendence.Arith.Scl.Pack.atomP _p34))
                ((Transcendence.Arith.Scl.Rules.mul_rules true (↑h : ℝ) (Params.B p ^ (8 : ℕ))⁻¹).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                    ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                      ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p53)) _p56 (nat_lit 3)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                          (Params.B p ^ (2 : ℕ))⁻¹
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p53)) _p57
                          ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (2 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1))
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p ^ (2 : ℕ))⁻¹
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p54)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomP _p55))
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                            (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 3)
                            (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false
                              (nat_lit 1) (nat_lit 4)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Asym.realNLe ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹)
                      ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) h_1)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑h : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.k p) : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p35) (Transcendence.Arith.Scl.Pack.atomP _p22)
                  (Transcendence.Arith.Scl.liftLe true (↑h : ℝ) (↑((4 : ℕ) * Params.k p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe h ((4 : ℕ) * Params.k p) hh)
                    (Transcendence.Arith.Scl.RealTerm.notLe (↑h : ℝ) Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.revLe
                        (Transcendence.Arith.Scl.RealTerm.le (↑h : ℝ) Transcendence.Arith.Scl.RealTerm.zero)
                        ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹) Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.skipGuard
                          (Transcendence.Arith.Scl.RealTerm.le (↑h : ℝ) Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                            (Params.B p ^ (8 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.RealTerm.le ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹)
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.Rules.mul_rules true (↑h : ℝ) (Params.B p ^ (8 : ℕ))⁻¹).2.2.2.2.2.2.1
                          ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (8 : ℕ))).2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (8 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                          ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹) ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                            ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p53)) _p56
                            (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                (Params.B p ^ (2 : ℕ))⁻¹
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p53)) _p57
                                ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).2.2.2.1
                                  (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (2 : ℕ)
                                      (Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1))
                              (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p ^ (2 : ℕ))⁻¹
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                  ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p54)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomP _p55))
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                                  (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 3)
                                  (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false
                                    (nat_lit 1) (nat_lit 4)
                                    (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.realNLe ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹)
                            ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) h_1)))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Rules.L true ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.atomP _p36)
                  (Transcendence.Arith.Scl.liftLt true ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                    ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Asym.realNLe ((↑h : ℝ) * (Params.B p ^ (8 : ℕ))⁻¹)
                      ((Params.B p ^ (2 : ℕ))⁻¹ / (4 : ℝ)) h_1)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p53)) _p56 (nat_lit 3)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          (Params.B p ^ (2 : ℕ))⁻¹
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p53)) _p57
                          ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (2 : ℕ))).2.1
                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (2 : ℕ) (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) ^ (4 : ℕ)) (Params.B p)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) ^ (4 : ℕ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p49))
                                  (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p49))
                                        (Transcendence.Arith.Scl.Pack.atomP _p51)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ))
                                      ((10 : ℝ) ^ (4 : ℕ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p51))
                                      (Transcendence.Arith.Scl.Pack.atomP _p50)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                        (nat_lit 10000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10)
                                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                  (Eq.refl true))
                                (Params.B_ge p)))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev (Params.B p ^ (2 : ℕ))⁻¹
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p54)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomP _p55))
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((Params.B p ^ (2 : ℕ))⁻¹ * (4 : ℝ)⁻¹)
                            (Params.B p ^ (2 : ℕ))⁻¹ false (nat_lit 1) (nat_lit 3)
                            (Transcendence.Arith.Scl.Rules.Scale.right (Params.B p ^ (2 : ℕ))⁻¹ (4 : ℝ)⁻¹ false
                              (nat_lit 1) (nat_lit 4)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                      (Eq.refl true))))))))))
    (Eq.refl true)
)
  simp only [Window.trims, depthWindow]
  apply Set.Icc_subset_Icc <;> linarith

/-- Target before restricting to a band. -/
def potential (i : ℕ) (P : Plane) : ℝ :=
  p.c * i * p.psi (P 0 / i)

lemma potential_le {i h : ℕ} (hi : i ≤ p.k)
    {P : Plane} (hP : P ∈ (depthWindow p).band i h) :
    potential p i P ≤ p.B ^ 4 := by
  have hc := p.c_pos
  calc
    _ ≤ p.c * i * q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (p.psi_upper ?_).trans ((depthWindow p).div_le hP)
      apply le_trans _ ((depthWindow p).band_bounds hP).1
      exact p.eta_pos.le.trans (depthWindow p).left_bound
    _ ≤ _ := by exact (
Classical.byContradiction fun (h : ¬(Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ) ≤ Params.B p ^ (4 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1239632));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
      _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1)) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p17;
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
  let _p35 := Transcendence.Arith.Scl.Pack.atomP _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p37 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.full _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.atomM _p34;
  let _p44 := Transcendence.Arith.Scl.Pack.atomM _p22;
  let _p45 := Transcendence.Arith.Scl.Pack.atomM _p41;
  let _p46 := Transcendence.Arith.Scl.Pack.atomM _p19;
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.full _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.full _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7935)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p27) _p35
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p37))
                    (Transcendence.Arith.Scl.Pack.atomM _p38) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p37))
                          (Transcendence.Arith.Scl.Pack.atomP _p39) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                          (Transcendence.Arith.Scl.Pack.atomM _p39))
                        (Transcendence.Arith.Scl.Pack.atomP _p38)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false (nat_lit 10000)
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 106249)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p18))
                (Transcendence.Arith.Scl.Pack.atomP _p42) Transcendence.Arith.Scl.Rules.one_rule)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 106249)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p42) (Transcendence.Arith.Scl.Pack.atomP _p41)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 4)
                    _p43)
                  (Transcendence.Arith.Scl.Pack.atomP _p40)
                  (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p30) (Transcendence.Arith.Scl.Pack.atomM _p28)
                  (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (60 : ℕ))).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 60)
                  _p43)
                (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (60 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7935)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p24)
                (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000)
                  (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7935)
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
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 4) _p44)
                  (Transcendence.Arith.Scl.Pack.atomM _p21))
                (Transcendence.Arith.Scl.Pack.atomP _p24)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625)
                  (Eq.refl true) (Eq.refl true))))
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
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 2) _p44)
                    (Transcendence.Arith.Scl.Pack.atomM _p20))
                  (Transcendence.Arith.Scl.Pack.atomP _p23)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25)
                    (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 31999)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p45
                  (Transcendence.Arith.Scl.Pack.atomP _p22) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7935)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4) _p46)
                (Transcendence.Arith.Scl.Pack.atomP _p21)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 2) _p46)
                (Transcendence.Arith.Scl.Pack.atomP _p20)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 25) (nat_lit 2) (nat_lit 5) (Eq.refl true)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 124)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p45)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p19))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p26) _p35
                  (Transcendence.Arith.Scl.liftLe true (↑(Params.k p) : ℝ) (Params.B p) (Params.k_le p)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑(Params.k p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                        (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                              (Transcendence.Arith.Scl.Pack.atomP _p50) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                              (Transcendence.Arith.Scl.Pack.atomM _p50))
                            (Transcendence.Arith.Scl.Pack.atomP _p49)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) (Params.k p) (Params.k_ge p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p25) _p35
                  (Transcendence.Arith.Scl.liftLe true ((100 : ℝ) * (↑q : ℝ)) (Params.B p) (Params.q_bound p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((100 : ℝ) * (↑q : ℝ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                      (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                            (Transcendence.Arith.Scl.Pack.atomP _p54)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                                (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                                      (Transcendence.Arith.Scl.Pack.atomP _p50) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                      (Transcendence.Arith.Scl.Pack.atomM _p50))
                                    (Transcendence.Arith.Scl.Pack.atomP _p49)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ)) ((100 : ℝ) * (↑q : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                            (Transcendence.Arith.Scl.Pack.atomM _p54))
                          (Transcendence.Arith.Scl.Pack.atomP _p53)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false
                            (nat_lit 100) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                      (Eq.refl true))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)))
                (Transcendence.Arith.Scl.Pack.atomM _p33)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p32)
                  (Transcendence.Arith.Scl.Pack.atomP _p31))
                ((Transcendence.Arith.Scl.Rules.mul_rules true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                                          (↑q : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (Params.B p ^ (4 : ℕ))
                    ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                    (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (4 : ℕ)
                        (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                    (Transcendence.Arith.Scl.Asym.realNLe ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                      (Params.B p ^ (4 : ℕ)) h)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.atomM _p31) (Transcendence.Arith.Scl.Pack.atomM _p23))
                (Transcendence.Arith.Scl.Pack.atomP _p25)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                      (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                      (Eq.refl true)).1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                      (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                            (Transcendence.Arith.Scl.Pack.atomP _p50) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                            (Transcendence.Arith.Scl.Pack.atomM _p50))
                          (Transcendence.Arith.Scl.Pack.atomP _p49)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (↑(Params.k p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p29)
                (Transcendence.Arith.Scl.Pack.atomP _p26)
                (Transcendence.Arith.Scl.liftLe true (↑i : ℝ) (↑(Params.k p) : ℝ)
                  (Transcendence.Arith.Scl.Asym.natLe i (Params.k p) hi)
                  (Transcendence.Arith.Scl.RealTerm.notLe (↑i : ℝ) Transcendence.Arith.Scl.RealTerm.zero
                    (Transcendence.Arith.Scl.revLe
                      (Transcendence.Arith.Scl.RealTerm.le (↑i : ℝ) Transcendence.Arith.Scl.RealTerm.zero)
                      ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ)) Transcendence.Arith.Scl.RealTerm.zero
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (60 : ℕ))⁻¹ (↑i : ℝ)).2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (60 : ℕ))).2.2.2.1
                          (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (60 : ℕ)
                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1))
                      (Transcendence.Arith.Scl.RealTerm.notLe ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                        Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                            Transcendence.Arith.Scl.RealTerm.zero)
                          ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ)) Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.skipGuard
                            (Transcendence.Arith.Scl.RealTerm.le ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                              Transcendence.Arith.Scl.RealTerm.zero)
                            (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.le ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                              Transcendence.Arith.Scl.RealTerm.zero)
                            (Transcendence.Arith.Scl.Rules.mul_rules true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                                            (↑q : ℝ)).2.2.2.2.2.2.1
                            (Transcendence.Arith.Scl.Rules.nat_rules q).1)
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (Params.B p ^ (4 : ℕ))
                            ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (4 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                            (Transcendence.Arith.Scl.Asym.realNLe ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                              (Params.B p ^ (4 : ℕ)) h)))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p40) (Transcendence.Arith.Scl.Pack.atomP _p33)
                  (Transcendence.Arith.Scl.liftLt true (Params.B p ^ (4 : ℕ))
                    ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                    (Transcendence.Arith.Scl.Asym.realNLe ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                      (Params.B p ^ (4 : ℕ)) h)
                    ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                        (Params.B p)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) ^ (4 : ℕ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p37))
                          (Transcendence.Arith.Scl.Pack.atomM _p38) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p37))
                                (Transcendence.Arith.Scl.Pack.atomP _p39) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (1 : ℝ)) ((10 : ℝ) ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 10000)
                                (Transcendence.Arith.Scl.Pack.atomM _p39))
                              (Transcendence.Arith.Scl.Pack.atomP _p38)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) ^ (4 : ℕ)) (1 : ℝ) false
                                (nat_lit 10000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Params.B_ge p))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                    (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p32)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p30)
                    (Transcendence.Arith.Scl.Pack.atomP _p29))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (60 : ℕ))⁻¹
                                            (↑i : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.RealTerm.notLe ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                      Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.revLe
                        (Transcendence.Arith.Scl.RealTerm.le ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                          Transcendence.Arith.Scl.RealTerm.zero)
                        ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ)) Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.skipGuard
                          (Transcendence.Arith.Scl.RealTerm.le ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.le ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.Rules.mul_rules true ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ))
                                          (↑q : ℝ)).2.2.2.2.2.2.1
                          (Transcendence.Arith.Scl.Rules.nat_rules q).1)
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (Params.B p ^ (4 : ℕ))
                          ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                          (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (4 : ℕ)
                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1
                          (Transcendence.Arith.Scl.Asym.realNLe ((Params.B p ^ (60 : ℕ))⁻¹ * (↑i : ℝ) * (↑q : ℝ))
                            (Params.B p ^ (4 : ℕ)) h))))))))))))
    (Eq.refl true)
)

/-- Jensen with degree weights `1,i`. -/
lemma potential_succ (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p (i + 1) (X + Y) ≤ potential p 1 X + potential p i Y := by
  have hi' : 0 < (i : ℝ) := by positivity
  have h := p.psi_convex.2 (Set.mem_univ (X 0)) (Set.mem_univ (Y 0 / i))
    (show 0 ≤ 1 / ((i : ℝ) + 1) by positivity)
    (show 0 ≤ i / ((i : ℝ) + 1) by positivity) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [show 1 / (i + 1) * X 0 + i / (i + 1) * (Y 0 / i) = (X 0 + Y 0) / (i + 1) by
    field_simp] at h
  simp only [potential, Nat.cast_add, Nat.cast_one, mul_one, div_one]
  refine (mul_le_mul_of_nonneg_left h
    (show 0 ≤ p.c * (i + 1) from mul_nonneg p.c_pos.le (by positivity))).trans ?_
  exact le_of_eq (by field_simp)

/-- The support of the controller can pay for the change of a
Lipschitz target in a momentum decomposition. -/
lemma lipschitz_shift {g : ℝ → ℝ} (hg : ∀ t u, g t - g u ≤ p.B ^ 4 * |t - u|)
    {K : Cell} (hw : Wide p K) (X Y : Plane) {d : ℝ} (hd : 0 < d) :
    p.c * d * g ((X + Y) 0 / d) ≤ K.support X + p.c * d * g (Y 0 / d) := by
  rw [← sub_le_iff_le_add, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (hg _ _) (mul_nonneg p.c_pos.le hd.le)).trans ?_
  rw [← sub_div, show (X + Y) 0 - Y 0 = X 0 from add_sub_cancel_right _ _,
    abs_div, abs_of_pos hd]
  calc
    _ = p.c * p.B ^ 4 * |X 0| := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by exact (
Classical.byContradiction fun (h : ¬(Params.B p ^ (60 : ℕ))⁻¹ * Params.B p ^ (4 : ℕ) ≤ Params.B p ^ (6000 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7473392));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ))) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * Params.B p ^ (4 : ℕ))) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))) _p6;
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
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 40004));
  let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) ^ (4 : ℕ)) _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.full _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.atomM _p22;
  let _p31 := Transcendence.Arith.Scl.Pack.atomP _p22;
  let _p32 := Transcendence.Arith.Scl.Pack.atomM _p28;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ)))
              (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * Params.B p ^ (4 : ℕ)))
              (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomP _p21)
              (Transcendence.Arith.Scl.liftLt true (Params.B p ^ (6000 : ℕ))
                ((Params.B p ^ (60 : ℕ))⁻¹ * Params.B p ^ (4 : ℕ))
                (Transcendence.Arith.Scl.Asym.realNLe ((Params.B p ^ (60 : ℕ))⁻¹ * Params.B p ^ (4 : ℕ))
                  (Params.B p ^ (6000 : ℕ)) h)
                ((Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (6000 : ℕ) (Eq.refl true)).2.1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((10 : ℝ) ^ (4 : ℕ))
                    (Params.B p)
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
                      (Eq.refl true))
                    (Params.B_ge p))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 643449)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p12))
                (Transcendence.Arith.Scl.Pack.atomP _p29) Transcendence.Arith.Scl.Rules.one_rule))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 643449)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.atomP _p28)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (6000 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 6000)
                  _p30)
                (Transcendence.Arith.Scl.Pack.atomP _p23)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (6000 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p20) (Transcendence.Arith.Scl.Pack.atomM _p18)
                (Transcendence.Arith.Scl.Rules.inv_rules true (Params.B p ^ (60 : ℕ))).1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Pack.atomM _p19) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p31)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (nat_lit 60)
                  _p30)
                (Transcendence.Arith.Scl.Pack.atomP _p18)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (60 : ℕ) (Eq.refl true)).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 48447)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10000) (nat_lit 1))
              (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p16)
              (Transcendence.Arith.Scl.Pack.atomP _p17)
              (Transcendence.Arith.Scl.Rules.Scale.liftUnit true ((10 : ℝ) ^ (4 : ℕ)) false (nat_lit 10000) (nat_lit 1)
                (Transcendence.Arith.Scl.Rules.Scale.pow (10 : ℝ) (4 : ℕ) (nat_lit 10) (nat_lit 1)
                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 48447)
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
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 193791)
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p32
                (Transcendence.Arith.Scl.Pack.atomP _p15) (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 48447)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p13))
                (Transcendence.Arith.Scl.Pack.atomP _p14)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 625) (nat_lit 4) (nat_lit 5) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 756)
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594) _p32)
                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) (Transcendence.Arith.Scl.Pack.atomP _p13))
                (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                    (Eq.refl true) (Eq.refl true)).1)))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 48447)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p17) _p31
                (Transcendence.Arith.Scl.liftLe true ((10 : ℝ) ^ (4 : ℕ)) (Params.B p) (Params.B_ge p)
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
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true ((Params.B p ^ (60 : ℕ))⁻¹ * Params.B p ^ (4 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (60 : ℕ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))))
                (Transcendence.Arith.Scl.Pack.atomM _p21)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p20)
                  (Transcendence.Arith.Scl.Pack.atomP _p19))
                ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.B p ^ (60 : ℕ))⁻¹
                                          (Params.B p ^ (4 : ℕ))).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (Params.B p ^ (6000 : ℕ))
                    ((Params.B p ^ (60 : ℕ))⁻¹ * Params.B p ^ (4 : ℕ))
                    (Transcendence.Arith.Scl.Rules.powEvenRules (Params.B p) (6000 : ℕ)
                        (Transcendence.Arith.Scl.Rules.powEven (nat_lit 3000))).1
                    (Transcendence.Arith.Scl.Asym.realNLe ((Params.B p ^ (60 : ℕ))⁻¹ * Params.B p ^ (4 : ℕ))
                      (Params.B p ^ (6000 : ℕ)) h)))))))))
    (Eq.refl true)
)) (abs_nonneg _)).trans (hw X)

lemma potential_shift {K : Cell} (hw : Wide p K) (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p i (X + Y) ≤ K.support X + potential p i Y := by
  refine lipschitz_shift p ?_ hw X Y (by positivity)
  intro t u
  have h := p.psi_lipschitz.dist_le_mul t u
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one] at h
  exact ((le_abs_self _).trans h).trans
    (mul_le_mul_of_nonneg_right (by exact (
Classical.byContradiction fun (h : ¬(1 : ℝ) ≤ Params.B p ^ (4 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 714080256));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.full _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.tail _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.tail _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.atomM _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.full _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.tail _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2724));
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.full _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.atomM _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 3912));
  let _p23 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) _p22;
  let _p24 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.full _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5776));
  let _p29 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p28;
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.full _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.atomP _p7;
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 6291460));
  let _p36 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p35;
  let _p37 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))) _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.full _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5505028));
  let _p42 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p)) _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.full _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4456456));
  let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.B p ^ (4 : ℕ)) _p47;
  let _p49 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.full _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.atomP _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.Slots.cons (↑q : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 404));
  let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons ((100 : ℝ) * (↑q : ℝ)) _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.full _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.tail _p56;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 16777215)
          (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ)) _p8
            (Transcendence.Arith.Scl.Pack.atomP _p5)
            (Transcendence.Arith.Scl.chainWW (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
              (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
              (Transcendence.Arith.Scl.RealTerm.eqGe (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
              (Transcendence.Arith.Scl.liftLe true (2 : ℝ) (↑q : ℝ)
                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p))
                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p10))
                  (Transcendence.Arith.Scl.Pack.atomM _p11) (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p10))
                        (Transcendence.Arith.Scl.Pack.atomP _p12) Transcendence.Arith.Scl.Rules.one_rule))
                    (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                      (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                        (Transcendence.Arith.Scl.Pack.atomM _p12))
                      (Transcendence.Arith.Scl.Pack.atomP _p11)
                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                  (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 262143)
          (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 425) _p8)
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomP _p6))
            (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) (1 : ℝ))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 425) (Transcendence.Arith.Scl.Pack.atomP _p20))
              (Transcendence.Arith.Scl.Pack.scaleM
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)) (nat_lit 64)
                (Transcendence.Arith.Scl.Pack.atomM _p19))
              (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                  (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p21
                    (Transcendence.Arith.Scl.Pack.atomP _p18)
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
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297) _p21)
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomP _p17))
                    (Transcendence.Arith.Scl.Pack.concludeLE
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297) (Transcendence.Arith.Scl.Pack.atomP _p27))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 25) (nat_lit 1)) (nat_lit 64)
                        (Transcendence.Arith.Scl.Pack.atomM _p26))
                      (nat_lit 1)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297)
                              (Transcendence.Arith.Scl.Pack.atomM _p27))
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                              (Transcendence.Arith.Scl.Pack.atomP _p25))
                            (Transcendence.Arith.Scl.Pack.concludeLE
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297)
                                (Transcendence.Arith.Scl.Pack.atomP _p33))
                              (Transcendence.Arith.Scl.Pack.scaleM
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 128)
                                (Transcendence.Arith.Scl.Pack.atomM _p31))
                              (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 593)
                                  (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                    (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.atomP _p32)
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
                                    (nat_lit 594) (Transcendence.Arith.Scl.Pack.atomM _p32))
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                    (Transcendence.Arith.Scl.Pack.atomP _p31))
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
                              (Transcendence.Arith.Scl.Pack.atomM _p25))
                            (Transcendence.Arith.Scl.Pack.atomP _p26)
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
                          (Transcendence.Arith.Scl.Pack.atomM _p18))
                        (Transcendence.Arith.Scl.Pack.atomM _p17))
                      (Transcendence.Arith.Scl.Pack.atomP _p19)
                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 100) (nat_lit 2) (nat_lit 2)
                        (nat_lit 25) (Eq.refl true) (Eq.refl true))))))
              (Eq.refl true)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
          (Transcendence.Arith.Scl.Pack.ofLT
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262144)
              (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
            (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
              (nat_lit 262144) (Transcendence.Arith.Scl.Pack.atomM _p4))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048577) _p34)
            (Transcendence.Arith.Scl.Pack.concludeLT
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262144)
                (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ))))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 262144) (Transcendence.Arith.Scl.Pack.atomP _p38))
              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048577) (Transcendence.Arith.Scl.Pack.atomM _p40))
              (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262144)
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                    (nat_lit 262144) (Transcendence.Arith.Scl.Pack.atomM _p39))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048577) (Transcendence.Arith.Scl.Pack.atomP _p40))
                  (Transcendence.Arith.Scl.Pack.concludeLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262144)
                      (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 262144) (Transcendence.Arith.Scl.Pack.atomP _p44))
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048577)
                      (Transcendence.Arith.Scl.Pack.atomM _p46))
                    (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))) (nat_lit 65536)
                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048577)
                          (Transcendence.Arith.Scl.Pack.atomP _p46))
                        (Transcendence.Arith.Scl.Pack.concludeLT
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                            (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ))))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 65536)
                            (Transcendence.Arith.Scl.Pack.atomP _p50))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048577)
                            (Transcendence.Arith.Scl.Pack.atomM _p52))
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLT (Params.B p ^ (4 : ℕ)) (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.atomM _p51) _p53
                              (Transcendence.Arith.Scl.Asym.realNLe (1 : ℝ) (Params.B p ^ (4 : ℕ)) h))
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
                                    (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)))
                          (Eq.refl true)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                            (Transcendence.Arith.Scl.Rules.L true (Params.B p)))
                          (Transcendence.Arith.Scl.Rules.L true (Params.B p ^ (4 : ℕ)))
                          (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.B p))
                            (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p44))
                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                          (Transcendence.Arith.Scl.Rules.npowLit true (Params.B p) (4 : ℕ) (Eq.refl true)).2.2.1)))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 262143)
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L true (Params.B p)) (Transcendence.Arith.Scl.Pack.atomM _p38)
                    (Transcendence.Arith.Scl.Pack.atomP _p39)
                    (Transcendence.Arith.Scl.liftLe true ((100 : ℝ) * (↑q : ℝ)) (Params.B p) (Params.q_bound p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((100 : ℝ) * (↑q : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p55))
                        (Transcendence.Arith.Scl.Pack.atomM _p56) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑q : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p55))
                              (Transcendence.Arith.Scl.Pack.atomP _p57)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p10))
                                  (Transcendence.Arith.Scl.Pack.atomM _p11) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p10))
                                        (Transcendence.Arith.Scl.Pack.atomP _p12)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                        (Transcendence.Arith.Scl.Pack.atomM _p12))
                                      (Transcendence.Arith.Scl.Pack.atomP _p11)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2)
                                        (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (↑q : ℝ)) ((100 : ℝ) * (↑q : ℝ))
                            (Transcendence.Arith.Scl.Pack.scaleM (↑q : ℝ) (nat_lit 100)
                              (Transcendence.Arith.Scl.Pack.atomM _p57))
                            (Transcendence.Arith.Scl.Pack.atomP _p56)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false
                              (nat_lit 100) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))))
                        (Eq.refl true))))))
              (Eq.refl true))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 61079487)
            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p3)) _p34
              Transcendence.Arith.Scl.Rules.one_rule))
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 16777215)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1)))
              (Transcendence.Arith.Scl.Rules.L true ((100 : ℝ) * (↑q : ℝ)))
              (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑q : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 100) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.atomM _p5) (Transcendence.Arith.Scl.Pack.atomM _p6))
              (Transcendence.Arith.Scl.Pack.atomP _p4)
              ((Transcendence.Arith.Scl.Rules.Scale.lift true ((100 : ℝ) * (↑q : ℝ)) (↑q : ℝ) false (nat_lit 100)
                    (nat_lit 1)
                    (Transcendence.Arith.Scl.Rules.Scale.left (100 : ℝ) (↑q : ℝ) false (nat_lit 100) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))
                    (Eq.refl true)).1
                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ) (↑q : ℝ)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p10))
                    (Transcendence.Arith.Scl.Pack.atomM _p11) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p10))
                          (Transcendence.Arith.Scl.Pack.atomP _p12) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                        (2 : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p12))
                        (Transcendence.Arith.Scl.Pack.atomP _p11)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                    (Eq.refl true))
                  (Transcendence.Arith.Scl.Asym.natLe (2 : ℕ) q (Params.q_ge p)))))))))
    (Eq.refl true)
)) (abs_nonneg _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
