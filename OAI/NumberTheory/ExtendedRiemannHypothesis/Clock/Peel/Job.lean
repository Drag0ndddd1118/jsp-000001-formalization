module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobPeel
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Geometry
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Run
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Propagate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Polytope
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Verification of Peel for one clock job

Given a realization over integer labels, the trace maps to a trace
in the target ring of Peel, and we apply `PeelGeom.peel_trace`.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped NumberField

private theorem horiz (p : Params) (P : Plane) : P 0 ≤ p.Z * ‖P‖ := by
  have hZ : 1 ≤ p.Z := by exact (
Classical.byContradiction fun (h : ¬(1 : ℝ) ≤ ((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 321923485532160));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
      _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.full _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.tail _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.tail _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.tail _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.atomM _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 637628));
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.full _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.tail _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
      _p9;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.full _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2678256));
  let _p21 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.full _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
  let _p26 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5612));
  let _p27 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.full _p28;
  let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
  let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p26;
  let _p33 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.full _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
  let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
  let _p37 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p32;
  let _p38 := Transcendence.Arith.Scl.Pack.full _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7148));
  let _p42 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p41;
  let _p43 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p42;
  let _p44 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.full _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 := Transcendence.Arith.Scl.Pack.tail _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.atomM _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 10712));
  let _p51 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      _p50;
  let _p52 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.full _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.tail _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 5776));
  let _p57 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p56;
  let _p58 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.full _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.tail _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.tail _p60;
  let _p62 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p63 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p62;
  let _p64 := Transcendence.Arith.Scl.Pack.full _p63;
  let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
  let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16324));
  let _p67 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p66;
  let _p68 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
      _p67;
  let _p69 := Transcendence.Arith.Scl.Pack.full _p68;
  let _p70 := Transcendence.Arith.Scl.Pack.tail _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.tail _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1077504));
  let _p73 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p72;
  let _p74 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
      _p73;
  let _p75 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.full _p75;
  let _p77 := Transcendence.Arith.Scl.Pack.tail _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.tail _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.tail _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 7660));
  let _p81 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      _p80;
  let _p82 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p81;
  let _p83 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p82;
  let _p84 := Transcendence.Arith.Scl.Pack.full _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.tail _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.tail _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.tail _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.atomM _p87;
  let _p89 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p26;
  let _p90 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p89;
  let _p91 := Transcendence.Arith.Scl.Pack.full _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.tail _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.tail _p92;
  let _p94 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p95 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p94;
  let _p96 := Transcendence.Arith.Scl.Pack.full _p95;
  let _p97 := Transcendence.Arith.Scl.Pack.tail _p96;
  let _p98 := Transcendence.Arith.Scl.Pack.atomP _p7;
  let _p99 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20185092));
  let _p100 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))) _p99;
  let _p101 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
      _p100;
  let _p102 := Transcendence.Arith.Scl.Pack.full _p101;
  let _p103 := Transcendence.Arith.Scl.Pack.tail _p102;
  let _p104 := Transcendence.Arith.Scl.Pack.tail _p103;
  let _p105 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4456456));
  let _p106 := Transcendence.Arith.Scl.Pack.Slots.cons (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) _p105;
  let _p107 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))) _p106;
  let _p108 := Transcendence.Arith.Scl.Pack.full _p107;
  let _p109 := Transcendence.Arith.Scl.Pack.tail _p108;
  let _p110 := Transcendence.Arith.Scl.Pack.tail _p109;
  let _p111 := Transcendence.Arith.Scl.Pack.atomP _p110;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 503316479)
          (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159375) (1 : ℝ))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
              (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)))
            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 159375) _p8)
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p6))
            (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159375) (1 : ℝ))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 159375) (Transcendence.Arith.Scl.Pack.atomP _p14))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomM _p13))
              (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159375) (1 : ℝ))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 159375)
                    (Transcendence.Arith.Scl.Pack.atomM _p14))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p12))
                  (Transcendence.Arith.Scl.Pack.concludeLE
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159375) (1 : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 159375) (Transcendence.Arith.Scl.Pack.atomP _p19))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)) (nat_lit 16)
                      (Transcendence.Arith.Scl.Pack.atomM _p17))
                    (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159375) (1 : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                          (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ))))
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 159375)
                          (Transcendence.Arith.Scl.Pack.atomM _p19))
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p18))
                        (Transcendence.Arith.Scl.Pack.concludeLE
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159375) (1 : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16)
                            (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ))))
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 159375)
                            (Transcendence.Arith.Scl.Pack.atomP _p24))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ))) (nat_lit 16)
                            (Transcendence.Arith.Scl.Pack.atomM _p25))
                          (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 499)
                              (Transcendence.Arith.Scl.Pack.ofLE
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1275)
                                  (Transcendence.Arith.Scl.Pack.atomM _p24))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                  (Transcendence.Arith.Scl.Pack.atomP _p23))
                                (Transcendence.Arith.Scl.Pack.concludeLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1275)
                                    (Transcendence.Arith.Scl.Pack.atomP _p31))
                                  (Transcendence.Arith.Scl.Pack.scaleM
                                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) (nat_lit 64)
                                    (Transcendence.Arith.Scl.Pack.atomM _p30))
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                        (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1275)
                                        (Transcendence.Arith.Scl.Pack.atomM _p31))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                        (Transcendence.Arith.Scl.Pack.atomP _p29))
                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                          (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)))
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1275)
                                          (Transcendence.Arith.Scl.Pack.atomP _p36))
                                        (Transcendence.Arith.Scl.Pack.scaleM
                                          (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (nat_lit 64)
                                          (Transcendence.Arith.Scl.Pack.atomM _p34))
                                        (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.ofLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                              (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)))
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1275)
                                              (Transcendence.Arith.Scl.Pack.atomM _p36))
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                              (Transcendence.Arith.Scl.Pack.atomP _p35))
                                            (Transcendence.Arith.Scl.Pack.concludeLE
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)))
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1275)
                                                (Transcendence.Arith.Scl.Pack.atomP _p40))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) (nat_lit 64)
                                                (Transcendence.Arith.Scl.Pack.atomM _p39))
                                              (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1275)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p40))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p38))
                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000)
                                                        (nat_lit 1)))
                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1275)
                                                      (Transcendence.Arith.Scl.Pack.atomP _p48))
                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000)
                                                        (nat_lit 1))
                                                      (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomM _p47))
                                                    (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 383)
                                                        (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                            (nat_lit 1))
                                                          _p49 (Transcendence.Arith.Scl.Pack.atomP _p46)
                                                          (Transcendence.Arith.Scl.chainWW (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                              (nat_lit 1))
                                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                                false (nat_lit 1) (nat_lit 0)
                                                                Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                                (nat_lit 1))
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                              (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.ofLE
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) (1 : ℝ))
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625)
                                                              (nat_lit 1)))
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 891)
                                                            _p49)
                                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                                            (Transcendence.Arith.Scl.Pack.atomP _p45))
                                                          (Transcendence.Arith.Scl.Pack.concludeLE
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891)
                                                              (1 : ℝ))
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                (nat_lit 15625) (nat_lit 1)))
                                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 891)
                                                              (Transcendence.Arith.Scl.Pack.atomP _p55))
                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                (nat_lit 15625) (nat_lit 1))
                                                              (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomM _p54))
                                                            (nat_lit 1)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 5)
                                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297)
                                                                    (1 : ℝ))
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                      (nat_lit 5) (nat_lit 1)))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                    (nat_lit 297)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p55))
                                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p53))
                                                                  (Transcendence.Arith.Scl.Pack.concludeLE
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 297) (1 : ℝ))
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 128)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                        (nat_lit 5) (nat_lit 1)))
                                                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297)
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p61))
                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                      (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                        (nat_lit 5) (nat_lit 1))
                                                                      (nat_lit 128)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p59))
                                                                    (nat_lit 1)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 593)
                                                                        (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p61)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p60)
                                                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                            (Transcendence.Arith.Scl.Rules.L true
                                                                              (2 : ℝ))
                                                                            (1 : ℝ)
                                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                              (Transcendence.Arith.Scl.Rules.L true
                                                                                (2 : ℝ))
                                                                              (1 : ℝ) false (nat_lit 1) (nat_lit 0)
                                                                              Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 594)
                                                                          (Transcendence.Arith.Scl.Rules.L true
                                                                            (2 : ℝ)))
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 256)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                            (nat_lit 5) (nat_lit 1)))
                                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                                          (nat_lit 594)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p60))
                                                                        (Transcendence.Arith.Scl.Pack.scaleP
                                                                          (nat_lit 256)
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p59))
                                                                        (Transcendence.Arith.Scl.Rules.Scale.enclose
                                                                            true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                                                                            (nat_lit 595) (Eq.refl true)
                                                                            (Eq.refl true)).1))
                                                                    (Eq.refl true))))
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                      (nat_lit 5) (nat_lit 1)))
                                                                  (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                    (nat_lit 15625) (nat_lit 1))
                                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                                    (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                      (nat_lit 5) (nat_lit 1))
                                                                    (nat_lit 6)
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p53))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p54)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true
                                                                    (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                                                                    (Eq.refl true)))))
                                                            (Eq.refl true)))
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                            (Transcendence.Arith.Scl.RealTerm.add
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                                  (nat_lit 1)))
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                (nat_lit 15625) (nat_lit 1)))
                                                            (Transcendence.Arith.Scl.Rules.Scale.K true
                                                              (nat_lit 1000000) (nat_lit 1))
                                                            (Transcendence.Arith.Scl.Pack.addM
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                                  (nat_lit 1)))
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true
                                                                (nat_lit 15625) (nat_lit 1))
                                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                                  (nat_lit 1))
                                                                (nat_lit 6) (Transcendence.Arith.Scl.Pack.atomM _p46))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p47)
                                                            (Transcendence.Arith.Scl.Rules.Scale.Kproduct true
                                                              (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625)
                                                              (Eq.refl true) (Eq.refl true))))))
                                                    (Eq.refl true)))
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000)
                                                      (nat_lit 1))
                                                    (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p38)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p39)
                                                    (Transcendence.Arith.Scl.Rules.Scale.liftUnit true
                                                      (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000) (nat_lit 1)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ))))))
                                              (Eq.refl true)))
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                                              (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.atomM _p35)
                                              (Transcendence.Arith.Scl.Pack.atomP _p34)
                                              (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ)
                                                (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                  (Params.lower p).1)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p63))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p63))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p65)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                      (↑(1000000 : ℕ) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                        (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                  (Eq.refl true))))))
                                        (Eq.refl true)))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                      (Transcendence.Arith.Scl.Pack.ofLE
                                        (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.atomM _p29)
                                        (Transcendence.Arith.Scl.Pack.atomP _p30)
                                        (Transcendence.Arith.Scl.liftLe true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                            (Params.lower p).2.1)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p63))
                                              (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p63))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p65)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                  (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                    (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                              (Eq.refl true))
                                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                              (Params.lower p).1))))))
                                  (Eq.refl true))))
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500)
                                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                                (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                                (Transcendence.Arith.Scl.Pack.scaleM
                                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) (nat_lit 500)
                                  (Transcendence.Arith.Scl.Pack.atomM _p23))
                                (Transcendence.Arith.Scl.Pack.atomP _p25)
                                (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                        (Eq.refl true)).2.2.1)))
                          (Eq.refl true)))
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                          (Transcendence.Arith.Scl.Pack.atomM _p18) (Transcendence.Arith.Scl.Pack.atomP _p17)
                          (Transcendence.Arith.Scl.Rules.compareEq true (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                            (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                  (Transcendence.Arith.Scl.Pack.ofLE
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p12)
                    (Transcendence.Arith.Scl.Pack.atomP _p13)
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
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p63))
                                (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p63))
                                      (Transcendence.Arith.Scl.Pack.atomP _p65) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p65))
                                    (Transcendence.Arith.Scl.Pack.atomP _p64)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                        (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))))))
              (Eq.refl true))))
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 62914559)
          (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3825) (1 : ℝ))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 3825) _p8)
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128) (Transcendence.Arith.Scl.Pack.atomP _p5))
            (Transcendence.Arith.Scl.Pack.concludeLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3825) (1 : ℝ))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3825) (Transcendence.Arith.Scl.Pack.atomP _p71))
              (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (nat_lit 128)
                (Transcendence.Arith.Scl.Pack.atomM _p70))
              (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3825) (1 : ℝ))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                    (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 3825) (Transcendence.Arith.Scl.Pack.atomM _p71))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128) (Transcendence.Arith.Scl.Pack.atomP _p69))
                  (Transcendence.Arith.Scl.Pack.concludeLE
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3825) (1 : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                      (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ))))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3825) (Transcendence.Arith.Scl.Pack.atomP _p79))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ))) (nat_lit 128)
                      (Transcendence.Arith.Scl.Pack.atomM _p77))
                    (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                        (Transcendence.Arith.Scl.Pack.ofLE
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                            (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)))
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1275)
                            (Transcendence.Arith.Scl.Pack.atomM _p79))
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomP _p78))
                          (Transcendence.Arith.Scl.Pack.concludeLE
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                              (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)))
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1275)
                              (Transcendence.Arith.Scl.Pack.atomP _p36))
                            (Transcendence.Arith.Scl.Pack.scaleM
                              (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (nat_lit 64)
                              (Transcendence.Arith.Scl.Pack.atomM _p34))
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLE
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                  (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1275)
                                  (Transcendence.Arith.Scl.Pack.atomM _p36))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                  (Transcendence.Arith.Scl.Pack.atomP _p35))
                                (Transcendence.Arith.Scl.Pack.concludeLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                    (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)))
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1275)
                                    (Transcendence.Arith.Scl.Pack.atomP _p40))
                                  (Transcendence.Arith.Scl.Pack.scaleM
                                    (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) (nat_lit 64)
                                    (Transcendence.Arith.Scl.Pack.atomM _p39))
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1)))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1275)
                                        (Transcendence.Arith.Scl.Pack.atomM _p40))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                        (Transcendence.Arith.Scl.Pack.atomP _p38))
                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1)))
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1275)
                                          (Transcendence.Arith.Scl.Pack.atomP _p48))
                                        (Transcendence.Arith.Scl.Pack.scaleM
                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                                          (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomM _p47))
                                        (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 383)
                                            (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p49
                                              (Transcendence.Arith.Scl.Pack.atomP _p46)
                                              (Transcendence.Arith.Scl.chainWW (1 : ℝ)
                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                                                    (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                                (Transcendence.Arith.Scl.RealTerm.eqGe
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) (1 : ℝ))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625)
                                                  (nat_lit 1)))
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 891) _p49)
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                                (Transcendence.Arith.Scl.Pack.atomP _p45))
                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) (1 : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625)
                                                    (nat_lit 1)))
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 891)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p55))
                                                (Transcendence.Arith.Scl.Pack.scaleM
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625)
                                                    (nat_lit 1))
                                                  (nat_lit 64) (Transcendence.Arith.Scl.Pack.atomM _p54))
                                                (nat_lit 1)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 5)
                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                          (nat_lit 1)))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p55))
                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                                                        (Transcendence.Arith.Scl.Pack.atomP _p53))
                                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                            (nat_lit 1)))
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p61))
                                                        (Transcendence.Arith.Scl.Pack.scaleM
                                                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                            (nat_lit 1))
                                                          (nat_lit 128) (Transcendence.Arith.Scl.Pack.atomM _p59))
                                                        (nat_lit 1)
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 593)
                                                            (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                              (Transcendence.Arith.Scl.Pack.atomM _p61)
                                                              (Transcendence.Arith.Scl.Pack.atomP _p60)
                                                              (Transcendence.Arith.Scl.RealTerm.eqGe
                                                                (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                  (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                                  false (nat_lit 1) (nat_lit 0)
                                                                  Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                                (nat_lit 1)))
                                                            (Transcendence.Arith.Scl.Pack.scaleM
                                                              (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                              (nat_lit 594) (Transcendence.Arith.Scl.Pack.atomM _p60))
                                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                              (Transcendence.Arith.Scl.Pack.atomP _p59))
                                                            (Transcendence.Arith.Scl.Rules.Scale.enclose true
                                                                (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595)
                                                                (Eq.refl true) (Eq.refl true)).1))
                                                        (Eq.refl true))))
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                          (nat_lit 1)))
                                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625)
                                                        (nat_lit 1))
                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                          (nat_lit 1))
                                                        (nat_lit 6) (Transcendence.Arith.Scl.Pack.atomM _p53))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p54)
                                                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625)
                                                        (nat_lit 6) (nat_lit 5) (Eq.refl true)))))
                                                (Eq.refl true)))
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.add
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625)
                                                    (nat_lit 1)))
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000)
                                                  (nat_lit 1))
                                                (Transcendence.Arith.Scl.Pack.addM
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625)
                                                    (nat_lit 1))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                                    (nat_lit 6) (Transcendence.Arith.Scl.Pack.atomM _p46))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                (Transcendence.Arith.Scl.Pack.atomP _p47)
                                                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000)
                                                  (nat_lit 6) (nat_lit 2) (nat_lit 15625) (Eq.refl true)
                                                  (Eq.refl true))))))
                                        (Eq.refl true)))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                                        (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.atomM _p38)
                                        (Transcendence.Arith.Scl.Pack.atomP _p39)
                                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false
                                          (nat_lit 1000000) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ))))))
                                  (Eq.refl true)))
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.atomM _p35) (Transcendence.Arith.Scl.Pack.atomP _p34)
                                  (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p63))
                                      (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p63))
                                            (Transcendence.Arith.Scl.Pack.atomP _p65)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p65))
                                          (Transcendence.Arith.Scl.Pack.atomP _p64)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))))))
                            (Eq.refl true))))
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                          (Transcendence.Arith.Scl.Pack.ofLE
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1275)
                              (Transcendence.Arith.Scl.Pack.atomM _p79))
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                              (Transcendence.Arith.Scl.Pack.atomP _p76))
                            (Transcendence.Arith.Scl.Pack.concludeLE
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1275)
                                (Transcendence.Arith.Scl.Pack.atomP _p87))
                              (Transcendence.Arith.Scl.Pack.scaleM
                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) (nat_lit 128)
                                (Transcendence.Arith.Scl.Pack.atomM _p86))
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 383)
                                  (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p88
                                    (Transcendence.Arith.Scl.Pack.atomP _p85)
                                    (Transcendence.Arith.Scl.chainWW (1 : ℝ)
                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                          (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false (nat_lit 1)
                                          (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                        (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLE
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) (1 : ℝ))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 891) _p88)
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                                      (Transcendence.Arith.Scl.Pack.atomP _p84))
                                    (Transcendence.Arith.Scl.Pack.concludeLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) (1 : ℝ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 891)
                                        (Transcendence.Arith.Scl.Pack.atomP _p93))
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                        (nat_lit 128) (Transcendence.Arith.Scl.Pack.atomM _p92))
                                      (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 2)
                                          (Transcendence.Arith.Scl.Pack.ofLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 297)
                                              (Transcendence.Arith.Scl.Pack.atomM _p93))
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 128)
                                              (Transcendence.Arith.Scl.Pack.atomP _p91))
                                            (Transcendence.Arith.Scl.Pack.concludeLE
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128)
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 297)
                                                (Transcendence.Arith.Scl.Pack.atomP _p61))
                                              (Transcendence.Arith.Scl.Pack.scaleM
                                                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                                (nat_lit 128) (Transcendence.Arith.Scl.Pack.atomM _p59))
                                              (nat_lit 1)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 593)
                                                  (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p61)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p60)
                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                                                        (nat_lit 1) (nat_lit 0)
                                                        Transcendence.Arith.Scl.Rules.Scale.logTwo))))
                                                (Transcendence.Arith.Scl.Pack.ofLE
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                                                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5)
                                                      (nat_lit 1)))
                                                  (Transcendence.Arith.Scl.Pack.scaleM
                                                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p60))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p59))
                                                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5)
                                                      (nat_lit 256) (nat_lit 594) (nat_lit 595) (Eq.refl true)
                                                      (Eq.refl true)).1))
                                              (Eq.refl true))))
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
                                              (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p91))
                                            (Transcendence.Arith.Scl.Pack.atomP _p92)
                                            (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3)
                                              (nat_lit 5) (Eq.refl true)))))
                                      (Eq.refl true)))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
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
                                          (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p85))
                                        (Transcendence.Arith.Scl.Pack.atomM _p84))
                                      (Transcendence.Arith.Scl.Pack.atomP _p86)
                                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3)
                                        (nat_lit 2) (nat_lit 125) (Eq.refl true) (Eq.refl true))))))
                              (Eq.refl true))))
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 8191)
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.add
                              (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                            (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                            (Transcendence.Arith.Scl.Pack.addM
                              (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
                              (Transcendence.Arith.Scl.Pack.atomM _p78) (Transcendence.Arith.Scl.Pack.atomM _p76))
                            (Transcendence.Arith.Scl.Pack.atomP _p77)
                            ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                                  (Eq.refl true)).1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p63))
                                  (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p63))
                                        (Transcendence.Arith.Scl.Pack.atomP _p65)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p65))
                                      (Transcendence.Arith.Scl.Pack.atomP _p64)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                        (nat_lit 1000000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                  (Transcendence.Arith.Scl.Pack.ofLE
                    (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p69)
                    (Transcendence.Arith.Scl.Pack.atomP _p70)
                    (Transcendence.Arith.Scl.liftLe true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                      (Params.lower p).2.2.2
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p95))
                        (Transcendence.Arith.Scl.Pack.atomM _p96) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p95))
                              (Transcendence.Arith.Scl.Pack.atomP _p97)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p63))
                                  (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p63))
                                        (Transcendence.Arith.Scl.Pack.atomP _p65)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p65))
                                      (Transcendence.Arith.Scl.Pack.atomP _p64)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                        (nat_lit 1000000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                            ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                              (Transcendence.Arith.Scl.Pack.atomM _p97))
                            (Transcendence.Arith.Scl.Pack.atomP _p96)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                              (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                        (Eq.refl true))))))
              (Eq.refl true)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.mul (nat_lit 2047)
          (Transcendence.Arith.Scl.Pack.ofLT
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3932160)
              (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)))
            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
            (Transcendence.Arith.Scl.Pack.scaleM
              (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)) (nat_lit 3932160)
              (Transcendence.Arith.Scl.Pack.atomM _p4))
            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048577) _p98)
            (Transcendence.Arith.Scl.Pack.concludeLT
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3932160)
                (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3932160) (Transcendence.Arith.Scl.Pack.atomP _p102))
              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048577) (Transcendence.Arith.Scl.Pack.atomM _p104))
              (nat_lit 0)
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                    (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                    (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p103))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048577) (Transcendence.Arith.Scl.Pack.atomP _p104))
                  (Transcendence.Arith.Scl.Pack.concludeLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomP _p108))
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048577)
                      (Transcendence.Arith.Scl.Pack.atomM _p110))
                    (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) (1 : ℝ)
                        (Transcendence.Arith.Scl.Pack.atomM _p109) _p111
                        (Transcendence.Arith.Scl.Asym.realNLe (1 : ℝ) (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                          h))
                      (Transcendence.Arith.Scl.Pack.ofLT
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                          (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))))
                        (Transcendence.Arith.Scl.RealTerm.add (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                          (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p108))
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p109)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p111))
                        ((Transcendence.Arith.Scl.Rules.log_rules true
                                (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))).2.1
                          (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1)))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)))
                    (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)) (nat_lit 60)
                      (Transcendence.Arith.Scl.Pack.atomM _p102))
                    (Transcendence.Arith.Scl.Pack.atomP _p103)
                    (Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                            (Eq.refl true)).2.2.1)))
              (Eq.refl true))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 80454564706303)
            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p3)) _p98
              Transcendence.Arith.Scl.Rules.one_rule))
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 8053063679)
            (Transcendence.Arith.Scl.Pack.ofEqRev
              (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
              (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
              (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p6)
                (Transcendence.Arith.Scl.Pack.atomM _p5))
              (Transcendence.Arith.Scl.Pack.atomP _p4)
              ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).2.2.2.2.2.2.2.2.2.2.1
                ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                    (↑(Params.m p) : ℝ)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                      ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                          (↑(Params.B p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                            (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p63))
                              (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p63))
                                    (Transcendence.Arith.Scl.Pack.atomP _p65) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p65))
                                  (Transcendence.Arith.Scl.Pack.atomP _p64)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                    (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p) (Params.lower p).2.2.1))
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                    ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p95))
                      (Transcendence.Arith.Scl.Pack.atomM _p96) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p95))
                            (Transcendence.Arith.Scl.Pack.atomP _p97)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p63))
                                (Transcendence.Arith.Scl.Pack.atomM _p64) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p63))
                                      (Transcendence.Arith.Scl.Pack.atomP _p65) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p65))
                                    (Transcendence.Arith.Scl.Pack.atomP _p64)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                            (Transcendence.Arith.Scl.Pack.atomM _p97))
                          (Transcendence.Arith.Scl.Pack.atomP _p96)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                              (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                      (Eq.refl true))
                    (Params.lower p).2.2.2))))))))
    (Eq.refl true)
)
  rw [← axis_inner]
  exact (real_inner_le_norm axis P).trans
    (mul_le_mul_of_nonneg_right (by simpa using hZ) (norm_nonneg P))

variable {K : Type} [Field K]
  {p : Params} {γ : 𝓞 K} {E : Type}
  {C : Type} [Fintype C] [DecidableEq C]
  {inside : C → Set Plane} {time : C → ℝ} {ends : Finset C}
  {h : Plane → ℝ} {wall : C → Cell}
  {e : Expr C (Letter p.B)}

/-- Peel on the realized end-cell sum. -/
theorem Job.peel (j : Job p γ E)
    (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)
    (geo : PeelGeom p j.Ux.support inside time ends h)
    (hw : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ (wall i).support P)
    (he : IsCorrection p time e)
    {T : View Plane E} (held : j.Held T) {r : E → 𝓞 K}
    (trace : Trace (fun i => T.center.HoldsOn (wall i)) j.letter j.y e ends r) :
    j.Peel T r := by
  intro n _ red V leV hpad
  let w i : Plane → ℝ := (wall i).support
  have run : Trace (fun i x => V.Knows p.q x (w i)) (fun l => red ∘ j.letter l)
      (red ∘ j.y) e ends (red ∘ r) :=
    trace.map (red.compLeft E) fun _ _ hx => ((hx.mono leV).map red).knows
  refine geo.peel_trace hw disj (fun i => (wall i).support_nonneg) ?_ ?_ (horiz p) he.forces run
  · intro l
    exact (((held.2 l).mono leV).map red).knows
  · intro k
    have hp := View.Knows.of_holds_single (q := p.q) ((hpad k).map red)
    refine hp.weaken fun Q => le_max_of_le_left ?_
    simp [plane_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
