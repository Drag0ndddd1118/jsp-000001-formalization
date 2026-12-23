module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Frequency bands for the high-digit low signals

One low signal per clock bit and per chunk. The dilation `l` in the tag test
selects a chunk; for that chunk, the scale condition on
the horizontal frequency forces `l * s` inside our low band, as in (a:band) of
the ERH paper. We use ratio 16 instead of 2 for the chunks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

variable (p : Params)

/-- The start of chunk `i`. Here `u` is the slack base `b` from the scale data (not
`p.b`, which is the upper speed bound). We use `p.B` chunks. -/
def chunkStart (u : ℝ) (i : Fin p.B) : ℝ := 16 ^ i.val / u

/-- The left endpoint of the low band for chunk `i`. The right endpoint
is `p.q` times this. -/
def freq (u : ℝ) (i : Fin p.B) : ℝ := chunkStart p u i * p.a / 8

private theorem exists_chunk {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, chunkStart p u i ≤ l ∧ l < 16 * chunkStart p u i := by
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((div_le_iff₀ hu).mp hl)
    (by norm_num : (1 : ℝ) < 16)
  have bound : i < p.B := by
    exact (
Classical.byContradiction fun (h : ¬i < Params.B p) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 76001704));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) ^ i)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑i : ℝ) * Transcendence.Arith.Scl.Rules.L false (16 : ℝ)) _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (l * u)) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false l) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false u) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (Real.exp (↑(Params.B p) : ℝ))) _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑(Params.m p) : ℝ)) _p6;
  let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.B p) : ℝ) _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.Slots.cons (↑i : ℝ) _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.full _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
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
  let _p24 := Transcendence.Arith.Scl.Pack.atomP _p13;
  let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons (16 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 68));
  let _p26 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p25;
  let _p27 := Transcendence.Arith.Scl.Pack.full _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.atomP _p18;
  let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p30;
  let _p32 := Transcendence.Arith.Scl.Pack.full _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
  let _p34 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 476));
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (16 : ℝ)) _p34;
  let _p36 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1)) _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.full _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 3104));
  let _p41 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1)) _p40;
  let _p42 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.full _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1076));
  let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p46;
  let _p48 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.full _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
            (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false (↑(Params.m p) : ℝ))
              (Transcendence.Arith.Scl.Rules.L false (Real.exp (↑(Params.B p) : ℝ)))
              (Transcendence.Arith.Scl.Pack.atomM _p16) (Transcendence.Arith.Scl.Pack.atomP _p17)
              (Transcendence.Arith.Scl.liftLe false (↑(Params.m p) : ℝ) (Real.exp (↑(Params.B p) : ℝ))
                (Params.m_upper p)
                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero u (↑(Params.m p) : ℝ) hu hu'))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 18999999)
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p11))
                (Transcendence.Arith.Scl.Pack.atomP _p23) Transcendence.Arith.Scl.Rules.one_rule))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 18)
              (Transcendence.Arith.Scl.Pack.ofLE (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                (Transcendence.Arith.Scl.Pack.atomM _p15) (Transcendence.Arith.Scl.Pack.atomP _p14)
                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 18)
            (Transcendence.Arith.Scl.Pack.ofLE (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
              (Transcendence.Arith.Scl.Pack.atomM _p14) _p24
              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.B_lower p))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
              (Transcendence.Arith.Scl.Pack.ofLE (↑(Params.B p) : ℝ) (↑i : ℝ) (Transcendence.Arith.Scl.Pack.atomM _p13)
                (Transcendence.Arith.Scl.Pack.atomP _p12) (Transcendence.Arith.Scl.Asym.natNLt i (Params.B p) h)))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
              (Transcendence.Arith.Scl.Pack.ofEqRev ((↑i : ℝ) * Transcendence.Arith.Scl.Rules.L false (16 : ℝ))
                (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) ^ i)) (Transcendence.Arith.Scl.Pack.atomM _p21)
                (Transcendence.Arith.Scl.Pack.atomP _p22)
                (Transcendence.Arith.Scl.Rules.pow_rules false (16 : ℝ) i).2.2.1)))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.mul (nat_lit 18)
            (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
              (↑(1000000 : ℕ) : ℝ)
              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000) (Transcendence.Arith.Scl.Pack.atomM _p23))
              (Transcendence.Arith.Scl.Pack.atomP _p15)
              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L false (Real.exp (↑(Params.B p) : ℝ)))
                (↑(Params.B p) : ℝ) (Transcendence.Arith.Scl.Pack.atomM _p17) _p24
                (Transcendence.Arith.Scl.Rules.exp_false (↑(Params.B p) : ℝ)).2))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 49)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false u)
                (Transcendence.Arith.Scl.Rules.L false (↑(Params.m p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p18)
                (Transcendence.Arith.Scl.Pack.atomP _p16)
                (Transcendence.Arith.Scl.liftLe false u (↑(Params.m p) : ℝ) hu' hu)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false ((16 : ℝ) ^ i))
                (Transcendence.Arith.Scl.Rules.L false (l * u)) (Transcendence.Arith.Scl.Pack.atomM _p22)
                (Transcendence.Arith.Scl.Pack.atomP _p20)
                (Transcendence.Arith.Scl.liftLe false ((16 : ℝ) ^ i) (l * u) hi
                  ((Transcendence.Arith.Scl.Rules.pow_rules false (16 : ℝ) i).2.1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (16 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                      (Transcendence.Arith.Scl.Pack.atomM _p28) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                            (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (1 : ℝ)) (16 : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 16)
                            (Transcendence.Arith.Scl.Pack.atomM _p27))
                          (Transcendence.Arith.Scl.Pack.atomP _p28)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (16 : ℝ) (1 : ℝ) false (nat_lit 16) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))
                      (Eq.refl true))))))
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L false (l * u))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false l)
                  (Transcendence.Arith.Scl.Rules.L false u))
                (Transcendence.Arith.Scl.Pack.atomM _p20)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p19) _p29)
                ((Transcendence.Arith.Scl.Rules.mul_rules false l u).2.2.2.2.2.2.2.2.2.2.1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((16 : ℝ) ^ i) (l * u)
                    ((Transcendence.Arith.Scl.Rules.pow_rules false (16 : ℝ) i).2.1
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (16 : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                        (Transcendence.Arith.Scl.Pack.atomM _p28) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                              (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (1 : ℝ)) (16 : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 16)
                              (Transcendence.Arith.Scl.Pack.atomM _p27))
                            (Transcendence.Arith.Scl.Pack.atomP _p28)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (16 : ℝ) (1 : ℝ) false (nat_lit 16) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))
                        (Eq.refl true)))
                    hi)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false l)
                (Transcendence.Arith.Scl.Rules.L false u) (Transcendence.Arith.Scl.Pack.atomM _p19) _p29
                (Transcendence.Arith.Scl.liftLe false l u hl'
                  (Transcendence.Arith.Scl.RealTerm.notLe l Transcendence.Arith.Scl.RealTerm.zero
                    (Transcendence.Arith.Scl.revLe
                      (Transcendence.Arith.Scl.RealTerm.le l Transcendence.Arith.Scl.RealTerm.zero) (l * u)
                      Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.skipGuard
                        (Transcendence.Arith.Scl.RealTerm.le l Transcendence.Arith.Scl.RealTerm.zero)
                        (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero u)
                        (Transcendence.Arith.Scl.RealTerm.le (l * u) Transcendence.Arith.Scl.RealTerm.zero)
                        (Transcendence.Arith.Scl.Rules.mul_rules false l u).2.2.2.2.2.2.1
                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero u hu))
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((16 : ℝ) ^ i) (l * u)
                        ((Transcendence.Arith.Scl.Rules.pow_rules false (16 : ℝ) i).2.1
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (16 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                            (Transcendence.Arith.Scl.Pack.atomM _p28) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                                  (Transcendence.Arith.Scl.Pack.atomP _p27) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (1 : ℝ)) (16 : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 16)
                                  (Transcendence.Arith.Scl.Pack.atomM _p27))
                                (Transcendence.Arith.Scl.Pack.atomP _p28)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (16 : ℝ) (1 : ℝ) false (nat_lit 16)
                                  (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))
                            (Eq.refl true)))
                        hi))))))
            (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (↑i : ℝ))
              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25)
                ((↑i : ℝ) * Transcendence.Arith.Scl.Rules.L false (16 : ℝ)))
              (Transcendence.Arith.Scl.Pack.scaleM (↑i : ℝ) (nat_lit 69) (Transcendence.Arith.Scl.Pack.atomM _p12))
              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 25) (Transcendence.Arith.Scl.Pack.atomP _p21))
              (Transcendence.Arith.Scl.Project.posLt (↑i : ℝ)
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (Transcendence.Arith.Scl.Rules.L false (16 : ℝ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (↑i : ℝ))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25)
                  ((↑i : ℝ) * Transcendence.Arith.Scl.Rules.L false (16 : ℝ)))
                (Transcendence.Arith.Scl.Monomial.Proof.scale (↑i : ℝ) (nat_lit 69) (1 : ℝ) (↑i : ℝ)
                  (Transcendence.Arith.Scl.Monomial.Proof.join ((↑i : ℝ) * (1 : ℝ)) (↑i : ℝ) ((↑i : ℝ) * (1 : ℝ))
                    (Transcendence.Arith.Scl.Monomial.Proof.merge (↑i : ℝ) (1 : ℝ) ((↑i : ℝ) * (1 : ℝ)) (1 : ℝ)
                      ((↑i : ℝ) * (1 : ℝ)) (Transcendence.Arith.Scl.Monomial.Proof.single (↑i : ℝ))
                      (Transcendence.Arith.Scl.Monomial.Proof.rfl' (1 : ℝ))
                      (Transcendence.Arith.Scl.Monomial.Proof.right ((↑i : ℝ) * (1 : ℝ))))
                    (Transcendence.Arith.Scl.Monomial.Proof.single (↑i : ℝ))))
                (Transcendence.Arith.Scl.Monomial.Proof.scale (↑i : ℝ) (nat_lit 25)
                  (Transcendence.Arith.Scl.Rules.L false (16 : ℝ))
                  ((↑i : ℝ) * Transcendence.Arith.Scl.Rules.L false (16 : ℝ))
                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                    ((↑i : ℝ) * Transcendence.Arith.Scl.Rules.L false (16 : ℝ))))
                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.B p) : ℝ) (↑i : ℝ)
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                    (↑(Params.B p) : ℝ)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p31))
                        (Transcendence.Arith.Scl.Pack.atomM _p32) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p31))
                              (Transcendence.Arith.Scl.Pack.atomP _p33) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p33))
                            (Transcendence.Arith.Scl.Pack.atomP _p32)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.q_lower p)))
                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.B_lower p)))
                  (Transcendence.Arith.Scl.Asym.natNLt i (Params.B p) h))
                (Transcendence.Arith.Scl.Pack.concludeLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (Transcendence.Arith.Scl.Rules.L false (16 : ℝ)))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 69) (Transcendence.Arith.Scl.Pack.atomP _p39))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (16 : ℝ)) (nat_lit 25)
                    (Transcendence.Arith.Scl.Pack.atomM _p38))
                  (nat_lit 0)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25)
                        (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                        (Transcendence.Arith.Scl.Pack.atomM _p39))
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 25) (Transcendence.Arith.Scl.Pack.atomP _p37))
                      (Transcendence.Arith.Scl.Pack.concludeLT
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25)
                          (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 69) (Transcendence.Arith.Scl.Pack.atomP _p45))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1)) (nat_lit 25)
                          (Transcendence.Arith.Scl.Pack.atomM _p44))
                        (nat_lit 3)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                (Transcendence.Arith.Scl.Pack.atomM _p45))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                (Transcendence.Arith.Scl.Pack.atomP _p43))
                              (Transcendence.Arith.Scl.Pack.concludeLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 69)
                                  (Transcendence.Arith.Scl.Pack.atomP _p51))
                                (Transcendence.Arith.Scl.Pack.scaleM
                                  (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) (nat_lit 100)
                                  (Transcendence.Arith.Scl.Pack.atomM _p49))
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                      (Transcendence.Arith.Scl.Pack.atomM _p51))
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                      (Transcendence.Arith.Scl.Pack.atomP _p50))
                                    Transcendence.Arith.Scl.Rules.log_two_false.1)
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1))
                                      (Transcendence.Arith.Scl.Pack.atomM _p50)
                                      (Transcendence.Arith.Scl.Pack.atomP _p49)
                                      (Transcendence.Arith.Scl.Rules.Scale.K2 false))))
                                (Eq.refl true))))
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 99)
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)))
                              (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1))
                              (Transcendence.Arith.Scl.Pack.scaleM
                                (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 2) (nat_lit 1)) (nat_lit 4)
                                (Transcendence.Arith.Scl.Pack.atomM _p43))
                              (Transcendence.Arith.Scl.Pack.atomP _p44)
                              (Transcendence.Arith.Scl.Rules.Scale.Kpower false (nat_lit 16) (nat_lit 4) (nat_lit 2)
                                (Eq.refl true)))))
                        (Eq.refl true)))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.Scale.K false (nat_lit 16) (nat_lit 1))
                        (Transcendence.Arith.Scl.Rules.L false (16 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p37)
                        (Transcendence.Arith.Scl.Pack.atomP _p38)
                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit false (16 : ℝ) false (nat_lit 16) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))
                  (Eq.refl true))))))))
    (Eq.refl true)
)
  refine ⟨⟨i, bound⟩, (div_le_iff₀ hu).mpr hi, ?_⟩
  unfold chunkStart
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ hu).mpr (by simpa only [pow_succ'] using hi')

theorem freq_pos {u : ℝ} (hu : 0 < u) (i : Fin p.B) : 0 < freq p u i := by
  exact (
Classical.byContradiction
  fun
    (h :
      ¬(0 : ℝ) <
          (16 : ℝ) ^ (↑i : ℕ) / u *
              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
            (8 : ℝ)) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 8));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.full _p1;
  let _p3 := Transcendence.Arith.Scl.Pack.tail _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p4;
  let _p6 := Transcendence.Arith.Scl.Pack.full _p5;
  let _p7 := Transcendence.Arith.Scl.Pack.tail _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) _p8;
  let _p10 := Transcendence.Arith.Scl.Pack.full _p9;
  let _p11 := Transcendence.Arith.Scl.Pack.tail _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) * (↑(Params.q p) : ℝ)) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.full _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.tail _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 68));
  let _p17 := Transcendence.Arith.Scl.Pack.Slots.cons (16 : ℝ) _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.full _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((16 : ℝ) ^ (↑i : ℕ) / u *
          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
        (8 : ℝ)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 36));
  let _p21 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((16 : ℝ) ^ (↑i : ℕ) / u *
        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
      _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.full _p21;
  let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p1))
        (Transcendence.Arith.Scl.Pack.atomP _p3)
        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ) ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
              (↑(Params.q p) : ℝ)
              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p5))
                (Transcendence.Arith.Scl.Pack.atomM _p6) (nat_lit 0)
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p5))
                      (Transcendence.Arith.Scl.Pack.atomP _p7) Transcendence.Arith.Scl.Rules.one_rule))
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                      (Transcendence.Arith.Scl.Pack.atomM _p7))
                    (Transcendence.Arith.Scl.Pack.atomP _p6)
                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                (Eq.refl true))
              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))
          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p9))
            (Transcendence.Arith.Scl.Pack.atomM _p11) (nat_lit 0)
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p9))
                  (Transcendence.Arith.Scl.Pack.atomP _p10)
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
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p5))
                              (Transcendence.Arith.Scl.Pack.atomM _p6) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p5))
                                    (Transcendence.Arith.Scl.Pack.atomP _p7) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p7))
                                  (Transcendence.Arith.Scl.Pack.atomP _p6)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                    (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p) (Params.lower p).2.2.1))))
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                  (Transcendence.Arith.Scl.Pack.atomM _p10))
                (Transcendence.Arith.Scl.Pack.atomP _p11)
                (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ)
                  false (nat_lit 4) (nat_lit 0)
                  (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false (nat_lit 4)
                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
            (Eq.refl true))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.ofLE ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
          Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p2)
          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p1))
          (Transcendence.Arith.Scl.chainWW ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ) Transcendence.Arith.Scl.RealTerm.zero
            (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
              (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))
            (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero
              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
              (Transcendence.Arith.Scl.revLt
                (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero
                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                Transcendence.Arith.Scl.RealTerm.zero
                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    ((10 : ℝ) * (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p13))
                    (Transcendence.Arith.Scl.Pack.atomM _p14) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p13))
                          (Transcendence.Arith.Scl.Pack.atomP _p15)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                            (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p5))
                              (Transcendence.Arith.Scl.Pack.atomM _p6) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p5))
                                    (Transcendence.Arith.Scl.Pack.atomP _p7) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p7))
                                  (Transcendence.Arith.Scl.Pack.atomP _p6)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                        ((10 : ℝ) * (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                          (Transcendence.Arith.Scl.Pack.atomM _p15))
                        (Transcendence.Arith.Scl.Pack.atomP _p14)
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                          false (nat_lit 10) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 10)
                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))
                (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero
                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                  (Transcendence.Arith.Scl.revLt
                    (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    Transcendence.Arith.Scl.RealTerm.zero
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                    (Transcendence.Arith.Scl.Rules.inv_rules true
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                    (Transcendence.Arith.Scl.RealTerm.notLt Transcendence.Arith.Scl.RealTerm.zero
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                      (Transcendence.Arith.Scl.revLt
                        (Transcendence.Arith.Scl.RealTerm.lt Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        Transcendence.Arith.Scl.RealTerm.zero
                        ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹).1
                          ((Transcendence.Arith.Scl.Rules.mul_rules true ((16 : ℝ) ^ (↑i : ℕ)) u⁻¹).1
                            ((Transcendence.Arith.Scl.Rules.pow_rules true (16 : ℝ) (↑i : ℕ)).2.1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (16 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p17))
                                (Transcendence.Arith.Scl.Pack.atomM _p18) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p17))
                                      (Transcendence.Arith.Scl.Pack.atomP _p19) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (1 : ℝ)) (16 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 16)
                                      (Transcendence.Arith.Scl.Pack.atomM _p19))
                                    (Transcendence.Arith.Scl.Pack.atomP _p18)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (16 : ℝ) (1 : ℝ) false (nat_lit 16)
                                      (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))
                                (Eq.refl true)))
                            ((Transcendence.Arith.Scl.Rules.inv_rules true u).2.1 hu)))
                        (Transcendence.Arith.Scl.chainWW
                          ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((16 : ℝ) ^ (↑i : ℕ) / u *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                          Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.RealTerm.eqGe
                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                            ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            (Transcendence.Arith.Scl.Monomial.Proof.dist ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                              ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              (Transcendence.Arith.Scl.Monomial.Proof.join
                                ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                                ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                  ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                  ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                    (1 : ℝ))
                                  ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                    ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.merge ((16 : ℝ) ^ (↑i : ℕ)) u⁻¹
                                    ((16 : ℝ) ^ (↑i : ℕ) * (1 : ℝ)) (u⁻¹ * (1 : ℝ))
                                    ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single ((16 : ℝ) ^ (↑i : ℕ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single u⁻¹)
                                    (Transcendence.Arith.Scl.Monomial.Proof.takeL ((16 : ℝ) ^ (↑i : ℕ)) (1 : ℝ)
                                      (u⁻¹ * (1 : ℝ)) (u⁻¹ * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.left (u⁻¹ * (1 : ℝ)))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))) (1 : ℝ)
                                    ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.right
                                      ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))))))
                                (Transcendence.Arith.Scl.Monomial.Proof.merge ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                  ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                    (1 : ℝ))
                                  ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                    ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.merge ((16 : ℝ) ^ (↑i : ℕ)) u⁻¹
                                    ((16 : ℝ) ^ (↑i : ℕ) * (1 : ℝ)) (u⁻¹ * (1 : ℝ))
                                    ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single ((16 : ℝ) ^ (↑i : ℕ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single u⁻¹)
                                    (Transcendence.Arith.Scl.Monomial.Proof.takeL ((16 : ℝ) ^ (↑i : ℕ)) (1 : ℝ)
                                      (u⁻¹ * (1 : ℝ)) (u⁻¹ * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.left (u⁻¹ * (1 : ℝ)))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.single
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                                  (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))) (1 : ℝ)
                                    ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.right
                                      ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))))))
                              (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                (nat_lit 1) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))
                          (Transcendence.Arith.Scl.Pack.concludeLE
                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                            Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomP _p22)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p21)) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  ((16 : ℝ) ^ (↑i : ℕ) / u *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    (8 : ℝ)⁻¹)
                                  Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p23)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p21))
                                  (Transcendence.Arith.Scl.Asym.realNLt (0 : ℝ)
                                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                      (8 : ℝ))
                                    h)))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                  ((16 : ℝ) ^ (↑i : ℕ) / u *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    (8 : ℝ)⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p22)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8)
                                  (Transcendence.Arith.Scl.Pack.atomP _p23))
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((16 : ℝ) ^ (↑i : ℕ) / u *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    (8 : ℝ)⁻¹)
                                  ((16 : ℝ) ^ (↑i : ℕ) / u *
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                  false (nat_lit 1) (nat_lit 7)
                                  (Transcendence.Arith.Scl.Rules.Scale.right
                                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                    (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                                    (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))))))
                            (Eq.refl true)))))))))))
        (Transcendence.Arith.Scl.Pack.ofEqRev ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p3)
          (Transcendence.Arith.Scl.Pack.atomP _p2)
          (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Params.B p) : ℝ) (↑((4 : ℕ) * Params.m p) : ℝ)
            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
            ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
            (Transcendence.Arith.Scl.Monomial.Proof.join ((↑(Params.B p) : ℝ) * (↑((4 : ℕ) * Params.m p) : ℝ))
              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
              ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
              (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.B p) : ℝ) (↑((4 : ℕ) * Params.m p) : ℝ)
                ((↑(Params.B p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.B p) : ℝ) (1 : ℝ)
                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                  (Transcendence.Arith.Scl.Monomial.Proof.left ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))
              (Transcendence.Arith.Scl.Monomial.Proof.merge (↑((4 : ℕ) * Params.m p) : ℝ) (↑(Params.B p) : ℝ)
                ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) ((↑(Params.B p) : ℝ) * (1 : ℝ))
                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                (Transcendence.Arith.Scl.Monomial.Proof.takeR (↑(Params.B p) : ℝ)
                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) (1 : ℝ) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                  (Transcendence.Arith.Scl.Monomial.Proof.right ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))))
            (Transcendence.Arith.Scl.Monomial.Proof.rfl' ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
            (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))))
    (Eq.refl true)
)

/-- (a:band), including enough horizontal speed to reach past the gap. -/
theorem exists_good_freq {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      freq p u i < l * s ∧ l * s < p.q * freq p u i ∧ 1 < p.V * s := by
  obtain ⟨i, hi, hi'⟩ := exists_chunk p hu hu' hl hl'
  refine ⟨i, fun s hs hs' => ?_⟩
  exact (
And.intro
  (Classical.byContradiction
    fun
      (h :
        ¬chunkStart p u i * ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
              (8 : ℝ) <
            l * s) ↦
    let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 68));
    let _p1 :=
      Transcendence.Arith.Scl.Pack.Slots.cons
        (Transcendence.Arith.Scl.Rules.L true
          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
        _p0;
    let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
    let _p3 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p2;
    let _p4 :=
      Transcendence.Arith.Scl.Pack.Slots.cons
        (Transcendence.Arith.Scl.Rules.L true
          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (4 : ℝ)⁻¹))
        _p3;
    let _p5 :=
      Transcendence.Arith.Scl.Pack.Slots.cons
        (Transcendence.Arith.Scl.Rules.L true
          (chunkStart p u i *
              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
            (8 : ℝ)⁻¹))
        _p4;
    let _p6 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p5;
    let _p7 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4)) _p6;
    let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (l * s)) _p7;
    let _p9 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1)) _p8;
    let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true l) _p9;
    let _p11 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8)) _p10;
    let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true s) _p11;
    let _p13 :=
      Transcendence.Arith.Scl.Pack.Slots.cons
        (Transcendence.Arith.Scl.Rules.L true
          (chunkStart p u i *
            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
        _p12;
    let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (chunkStart p u i)) _p13;
    let _p15 := Transcendence.Arith.Scl.Pack.full _p14;
    let _p16 := Transcendence.Arith.Scl.Pack.tail _p15;
    let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
    let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
    let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
    let _p20 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (chunkStart p u i) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 72));
    let _p21 := Transcendence.Arith.Scl.Pack.Slots.cons l _p20;
    let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * chunkStart p u i) _p21;
    let _p23 := Transcendence.Arith.Scl.Pack.full _p22;
    let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
    let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
    let _p26 := Transcendence.Arith.Scl.Pack.atomM _p25;
    let _p27 := Transcendence.Arith.Scl.Pack.tail _p19;
    let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
    let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
    let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
    let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
    let _p32 := Transcendence.Arith.Scl.Pack.tail _p31;
    let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
    let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
    let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
    let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
    let _p37 := Transcendence.Arith.Scl.Pack.atomP _p30;
    let _p38 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
    let _p39 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) * (↑(Params.q p) : ℝ)) _p38;
    let _p40 := Transcendence.Arith.Scl.Pack.full _p39;
    let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
    let _p42 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
    let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p42;
    let _p44 := Transcendence.Arith.Scl.Pack.full _p43;
    let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
    let _p46 :=
      Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
        (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
    let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) _p46;
    let _p48 := Transcendence.Arith.Scl.Pack.full _p47;
    let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
    let _p50 :=
      Transcendence.Arith.Scl.Pack.Slots.cons
        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
        (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
    let _p51 :=
      Transcendence.Arith.Scl.Pack.Slots.cons
        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (4 : ℝ)⁻¹) _p50;
    let _p52 := Transcendence.Arith.Scl.Pack.full _p51;
    let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
    let _p54 :=
      Transcendence.Arith.Scl.Pack.Slots.cons (chunkStart p u i) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 132));
    let _p55 := Transcendence.Arith.Scl.Pack.Slots.cons l _p54;
    let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * chunkStart p u i) _p55;
    let _p57 := Transcendence.Arith.Scl.Pack.full _p56;
    let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
    let _p59 := Transcendence.Arith.Scl.Pack.atomM _p58;
    let _p60 := Transcendence.Arith.Scl.Pack.tail _p58;
    Transcendence.Arith.Scl.Pack.finish
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (chunkStart p u i))
              (Transcendence.Arith.Scl.Rules.L true l) (Transcendence.Arith.Scl.Pack.atomM _p15)
              (Transcendence.Arith.Scl.Pack.atomP _p19)
              (Transcendence.Arith.Scl.liftLe true (chunkStart p u i) l hi
                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (chunkStart p u i)
                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p22)) _p26 (nat_lit 14)
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l _p26
                      (Transcendence.Arith.Scl.Pack.atomP _p24) hi)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i)
                        (Transcendence.Arith.Scl.Pack.atomM _p24) (Transcendence.Arith.Scl.Pack.atomP _p23) hi')
                      (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                        (Transcendence.Arith.Scl.Pack.atomM _p23)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p25))
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i) (chunkStart p u i)
                          false (nat_lit 16) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false (nat_lit 16)
                            (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                  (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p14))
                (Transcendence.Arith.Scl.Pack.atomP _p36) Transcendence.Arith.Scl.Rules.one_rule)
              (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p36) (Transcendence.Arith.Scl.Pack.atomP _p34)
                (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ) false
                  (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.atomM _p34) _p37 (Transcendence.Arith.Scl.Rules.Scale.K2 true))
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p37)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.neg
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
                (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.atomP _p33))
                (Transcendence.Arith.Scl.Pack.atomP _p29) (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 4)))
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3)
                  (Transcendence.Arith.Scl.Pack.atomM _p30))
                (Transcendence.Arith.Scl.Pack.atomP _p27)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 8) (nat_lit 3) (nat_lit 2) (Eq.refl true))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8))
              (Transcendence.Arith.Scl.RealTerm.neg
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1)))
              (Transcendence.Arith.Scl.Pack.atomM _p18) (Transcendence.Arith.Scl.Pack.atomM _p27)
              (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 8)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4)))
                (Transcendence.Arith.Scl.Rules.L true
                  ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (4 : ℝ)⁻¹))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
                  (Transcendence.Arith.Scl.Pack.atomM _p35) (Transcendence.Arith.Scl.Pack.atomM _p29))
                (Transcendence.Arith.Scl.Pack.atomP _p32)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                        (4 : ℝ)⁻¹)
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) false
                      (nat_lit 1) (nat_lit 4)
                      (Transcendence.Arith.Scl.Rules.Scale.right
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                        (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                        (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))
                      (Eq.refl true)).1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                    ((Transcendence.Arith.Scl.Rules.inv_rules true
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                          (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                (Transcendence.Arith.Scl.Pack.atomP _p41)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                    (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                                        (Transcendence.Arith.Scl.Pack.atomP _p44)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                (Transcendence.Arith.Scl.Pack.atomM _p41))
                              (Transcendence.Arith.Scl.Pack.atomP _p40)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                  (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                (↑(Params.B p) : ℝ)).1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                                (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.m p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                      (Transcendence.Arith.Scl.Pack.atomP _p48)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                          ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                  (Eq.refl true)).2.1
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                      (↑(1000000 : ℕ) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                        (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                  (Eq.refl true))
                                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                  (Params.lower p).1))
                                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                (Params.lower p).2.1)))
                                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                            (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                          (Params.lower p).2.2.1))))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Pack.atomM _p48))
                                    (Transcendence.Arith.Scl.Pack.atomP _p49)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                        (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                              (↑(Params.B p) : ℝ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                  (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                        (Transcendence.Arith.Scl.Pack.atomP _p45)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p45))
                                      (Transcendence.Arith.Scl.Pack.atomP _p44)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                        (nat_lit 1000000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                    (Transcendence.Arith.Scl.RealTerm.eqGe
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                      (Transcendence.Arith.Scl.Rules.Scale.linear
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                        (nat_lit 1) (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                          (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))
              (Transcendence.Arith.Scl.Pack.ofLE
                (Transcendence.Arith.Scl.Rules.L true
                  ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (4 : ℝ)⁻¹))
                (Transcendence.Arith.Scl.Rules.L true s) (Transcendence.Arith.Scl.Pack.atomM _p32)
                (Transcendence.Arith.Scl.Pack.atomP _p17)
                (Transcendence.Arith.Scl.liftLe true
                  ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (4 : ℝ)⁻¹)
                  s hs
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                      (4 : ℝ)⁻¹)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p51))
                    (Transcendence.Arith.Scl.Pack.atomM _p52) (nat_lit 3)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p51))
                        (Transcendence.Arith.Scl.Pack.atomP _p53)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((Transcendence.Arith.Scl.Rules.inv_rules true
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                            ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                                (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                      (Transcendence.Arith.Scl.Pack.atomP _p41)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                          (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p45))
                                              (Transcendence.Arith.Scl.Pack.atomP _p44)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                false (nat_lit 1000000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                          (Params.lower p).1))))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                      (Transcendence.Arith.Scl.Pack.atomM _p41))
                                    (Transcendence.Arith.Scl.Pack.atomP _p40)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                        (nat_lit 10) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                      (↑(Params.B p) : ℝ)).1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                                      (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(Params.m p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p47))
                                            (Transcendence.Arith.Scl.Pack.atomP _p48)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                        (500 : ℕ) (Eq.refl true)).2.1
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                      (↑(Params.q p) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                          (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                        (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                              Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                              (1 : ℝ))
                                                            (↑(1000000 : ℕ) : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                              (nat_lit 1000000)
                                                              (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                              (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                              (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                        (Eq.refl true))
                                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                        (Params.lower p).1))
                                                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                      (Params.lower p).2.1)))
                                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                  ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                  (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                              (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                                (Params.lower p).2.2.1))))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                            (Transcendence.Arith.Scl.Pack.atomM _p48))
                                          (Transcendence.Arith.Scl.Pack.atomP _p49)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false (nat_lit 4)
                                            (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                              false (nat_lit 4) (nat_lit 1)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                        (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p43))
                                              (Transcendence.Arith.Scl.Pack.atomP _p45)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p45))
                                            (Transcendence.Arith.Scl.Pack.atomP _p44)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                              false (nat_lit 1000000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                        (Params.lower p).1))
                                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                      (Params.lower p).2.1)))
                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                  (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                          (Transcendence.Arith.Scl.RealTerm.eqGe
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                            (Transcendence.Arith.Scl.Rules.Scale.linear
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                              (nat_lit 1) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (4 : ℝ)⁻¹))
                        (Transcendence.Arith.Scl.Pack.atomM _p53)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomP _p52))
                        (Transcendence.Arith.Scl.Rules.Scale.linear
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (4 : ℝ)⁻¹)
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                          false (nat_lit 1) (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.Scale.right
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                            (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                            (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (l * s))
                (Transcendence.Arith.Scl.Rules.L true
                  (chunkStart p u i *
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                    (8 : ℝ)⁻¹))
                (Transcendence.Arith.Scl.Pack.atomM _p28) (Transcendence.Arith.Scl.Pack.atomP _p31)
                (Transcendence.Arith.Scl.liftLe true (l * s)
                  (chunkStart p u i *
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                    (8 : ℝ)⁻¹)
                  (Transcendence.Arith.Scl.Asym.realNLt
                    (chunkStart p u i *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                      (8 : ℝ))
                    (l * s) h)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true l s).1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero l
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56)) _p59 (nat_lit 14)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                          (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l
                            (Transcendence.Arith.Scl.Pack.atomM _p60) (Transcendence.Arith.Scl.Pack.atomP _p58) hi))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i) _p59
                            (Transcendence.Arith.Scl.Pack.atomP _p57) hi')
                          (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                            (Transcendence.Arith.Scl.Pack.atomM _p57)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p60))
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i) (chunkStart p u i)
                              false (nat_lit 16) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false (nat_lit 16)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                        (4 : ℝ)⁻¹)
                      s
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                          (4 : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p51))
                        (Transcendence.Arith.Scl.Pack.atomM _p52) (nat_lit 3)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p51))
                            (Transcendence.Arith.Scl.Pack.atomP _p53)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((Transcendence.Arith.Scl.Rules.inv_rules true
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                                    (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                          (Transcendence.Arith.Scl.Pack.atomP _p41)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p43))
                                              (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                  (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                    (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                              (Eq.refl true))
                                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                              (Params.lower p).1))))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                          (Transcendence.Arith.Scl.Pack.atomM _p41))
                                        (Transcendence.Arith.Scl.Pack.atomP _p40)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                            (nat_lit 10) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                          (↑(Params.B p) : ℝ)).1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                                          (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p47))
                                                (Transcendence.Arith.Scl.Pack.atomP _p48)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                    ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                            (500 : ℕ) (Eq.refl true)).2.1
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                        (↑(Params.B p) : ℝ)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                          (↑(Params.q p) : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroP
                                                              (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                            (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                  (nat_lit 1000000) (1 : ℝ))
                                                                (↑(1000000 : ℕ) : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                  (nat_lit 1000000)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                  (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                                  (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                    (1000000 : ℕ)))))
                                                            (Eq.refl true))
                                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                            (Params.lower p).1))
                                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                          (Params.lower p).2.1)))
                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                      (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                                  (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                    (Params.m p) (Params.lower p).2.2.1))))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                                (Transcendence.Arith.Scl.Pack.atomM _p48))
                                              (Transcendence.Arith.Scl.Pack.atomP _p49)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                (nat_lit 4) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                  (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p43))
                                            (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.lower p).1))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                          (Params.lower p).2.1)))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                      ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                      (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                              (Transcendence.Arith.Scl.RealTerm.eqGe
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 1) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (4 : ℝ)⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p53)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomP _p52))
                            (Transcendence.Arith.Scl.Rules.Scale.linear
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (4 : ℝ)⁻¹)
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                              false (nat_lit 1) (nat_lit 3)
                              (Transcendence.Arith.Scl.Rules.Scale.right
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                                (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                        (Eq.refl true))
                      hs))))
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true l)
                  (Transcendence.Arith.Scl.Rules.L true s))
                (Transcendence.Arith.Scl.Rules.L true (l * s))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true l)
                  (Transcendence.Arith.Scl.Rules.L true s) (Transcendence.Arith.Scl.Pack.atomM _p19)
                  (Transcendence.Arith.Scl.Pack.atomM _p17))
                (Transcendence.Arith.Scl.Pack.atomP _p28)
                ((Transcendence.Arith.Scl.Rules.mul_rules true l s).2.2.2.2.2.2.2.2.2.2.1
                  ((Transcendence.Arith.Scl.Rules.mul_rules true l s).1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero l
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56)) _p59 (nat_lit 14)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                          (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l
                            (Transcendence.Arith.Scl.Pack.atomM _p60) (Transcendence.Arith.Scl.Pack.atomP _p58) hi))
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i) _p59
                            (Transcendence.Arith.Scl.Pack.atomP _p57) hi')
                          (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                            (Transcendence.Arith.Scl.Pack.atomM _p57)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p60))
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i) (chunkStart p u i)
                              false (nat_lit 16) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false (nat_lit 16)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                        (4 : ℝ)⁻¹)
                      s
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                          (4 : ℝ)⁻¹)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p51))
                        (Transcendence.Arith.Scl.Pack.atomM _p52) (nat_lit 3)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p51))
                            (Transcendence.Arith.Scl.Pack.atomP _p53)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((Transcendence.Arith.Scl.Rules.inv_rules true
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                                    (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                          (Transcendence.Arith.Scl.Pack.atomP _p41)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p43))
                                              (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                  (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                    (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                              (Eq.refl true))
                                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                              (Params.lower p).1))))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                          (Transcendence.Arith.Scl.Pack.atomM _p41))
                                        (Transcendence.Arith.Scl.Pack.atomP _p40)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                            (nat_lit 10) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                          (↑(Params.B p) : ℝ)).1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                                          (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p47))
                                                (Transcendence.Arith.Scl.Pack.atomP _p48)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                    ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                            (500 : ℕ) (Eq.refl true)).2.1
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                        (↑(Params.B p) : ℝ)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                          (↑(Params.q p) : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.concludeLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroP
                                                              (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                            (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Pack.sum
                                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                                    (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                                  (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                  (nat_lit 1000000) (1 : ℝ))
                                                                (↑(1000000 : ℕ) : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                  (nat_lit 1000000)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                  (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                                  (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                    (1000000 : ℕ)))))
                                                            (Eq.refl true))
                                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                            (Params.lower p).1))
                                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                          (Params.lower p).2.1)))
                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                      (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                                  (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                    (Params.m p) (Params.lower p).2.2.1))))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                                (Transcendence.Arith.Scl.Pack.atomM _p48))
                                              (Transcendence.Arith.Scl.Pack.atomP _p49)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                (nat_lit 4) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                  (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p43))
                                            (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.lower p).1))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                          (Params.lower p).2.1)))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                      ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                      (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                              (Transcendence.Arith.Scl.RealTerm.eqGe
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 1) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (4 : ℝ)⁻¹))
                            (Transcendence.Arith.Scl.Pack.atomM _p53)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomP _p52))
                            (Transcendence.Arith.Scl.Rules.Scale.linear
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (4 : ℝ)⁻¹)
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                              false (nat_lit 1) (nat_lit 3)
                              (Transcendence.Arith.Scl.Rules.Scale.right
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                                (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                        (Eq.refl true))
                      hs)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true
                  (chunkStart p u i *
                    ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (chunkStart p u i))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)))
                (Transcendence.Arith.Scl.Pack.atomM _p16)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p15)
                  (Transcendence.Arith.Scl.Pack.atomP _p35))
                ((Transcendence.Arith.Scl.Rules.mul_rules true (chunkStart p u i)
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).2.2.2.2.2.2.2.2.2.2.1
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (chunkStart p u i)
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (chunkStart p u i)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p22)) _p26 (nat_lit 14)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l _p26
                          (Transcendence.Arith.Scl.Pack.atomP _p24) hi)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i)
                            (Transcendence.Arith.Scl.Pack.atomM _p24) (Transcendence.Arith.Scl.Pack.atomP _p23) hi')
                          (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                            (Transcendence.Arith.Scl.Pack.atomM _p23)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p25))
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i) (chunkStart p u i)
                              false (nat_lit 16) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false (nat_lit 16)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      ((Transcendence.Arith.Scl.Rules.inv_rules true
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                            (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                  (Transcendence.Arith.Scl.Pack.atomP _p41)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                      (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p43))
                                            (Transcendence.Arith.Scl.Pack.atomP _p45)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p45))
                                          (Transcendence.Arith.Scl.Pack.atomP _p44)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.lower p).1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                  (↑(Params.B p) : ℝ)).1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                                  (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                        (Transcendence.Arith.Scl.Pack.atomP _p48)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                    (Eq.refl true)).2.1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                  (Params.lower p).2.1)))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                            (Params.lower p).2.2.1))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                        (Transcendence.Arith.Scl.Pack.atomM _p48))
                                      (Transcendence.Arith.Scl.Pack.atomP _p49)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                          false (nat_lit 4) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                (↑(Params.B p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                    (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                                        (Transcendence.Arith.Scl.Pack.atomP _p44)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                              (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                      (Transcendence.Arith.Scl.RealTerm.eqGe
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                        (Transcendence.Arith.Scl.Rules.Scale.linear
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                          (nat_lit 1) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                            (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true
                  (chunkStart p u i *
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                    (8 : ℝ)⁻¹))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true
                    (chunkStart p u i *
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8)))
                (Transcendence.Arith.Scl.Pack.atomM _p31)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p16)
                  (Transcendence.Arith.Scl.Pack.atomP _p18))
                ((Transcendence.Arith.Scl.Rules.Scale.lift true
                      (chunkStart p u i *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                        (8 : ℝ)⁻¹)
                      (chunkStart p u i *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                      false (nat_lit 1) (nat_lit 8)
                      (Transcendence.Arith.Scl.Rules.Scale.right
                        (chunkStart p u i *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                        (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                        (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8))))
                      (Eq.refl true)).1
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (chunkStart p u i)
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (chunkStart p u i)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p22)) _p26 (nat_lit 14)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l _p26
                          (Transcendence.Arith.Scl.Pack.atomP _p24) hi)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i)
                            (Transcendence.Arith.Scl.Pack.atomM _p24) (Transcendence.Arith.Scl.Pack.atomP _p23) hi')
                          (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                            (Transcendence.Arith.Scl.Pack.atomM _p23)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16) (Transcendence.Arith.Scl.Pack.atomP _p25))
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i) (chunkStart p u i)
                              false (nat_lit 16) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false (nat_lit 16)
                                (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      ((Transcendence.Arith.Scl.Rules.inv_rules true
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p39))
                            (Transcendence.Arith.Scl.Pack.atomM _p40) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p39))
                                  (Transcendence.Arith.Scl.Pack.atomP _p41)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                      (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p43))
                                            (Transcendence.Arith.Scl.Pack.atomP _p45)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p45))
                                          (Transcendence.Arith.Scl.Pack.atomP _p44)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.lower p).1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                  (Transcendence.Arith.Scl.Pack.atomM _p41))
                                (Transcendence.Arith.Scl.Pack.atomP _p40)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                  (↑(Params.B p) : ℝ)).1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                                  (Transcendence.Arith.Scl.Pack.atomM _p49) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                        (Transcendence.Arith.Scl.Pack.atomP _p48)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                    (Eq.refl true)).2.1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p43))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p44)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                  (Params.lower p).2.1)))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                            (Params.lower p).2.2.1))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                        (Transcendence.Arith.Scl.Pack.atomM _p48))
                                      (Transcendence.Arith.Scl.Pack.atomP _p49)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                          false (nat_lit 4) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                (↑(Params.B p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                    (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                                        (Transcendence.Arith.Scl.Pack.atomP _p44)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                              (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                      (Transcendence.Arith.Scl.RealTerm.eqGe
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                        (Transcendence.Arith.Scl.Rules.Scale.linear
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                          (nat_lit 1) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                            (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))))))
      (Eq.refl true))
  (And.intro
    (Classical.byContradiction
      fun
        (h :
          ¬l * s <
              (↑(Params.q p) : ℝ) *
                (chunkStart p u i *
                    ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                  (8 : ℝ))) ↦
      let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16784));
      let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
      let _p2 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))))
          _p1;
      let _p3 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))) _p2;
      let _p4 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))) _p3;
      let _p5 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
          _p4;
      let _p6 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ))) _p5;
      let _p7 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p6;
      let _p8 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) * chunkStart p u i))
          _p7;
      let _p9 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((8 : ℝ) * ((10 : ℝ) / ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
          _p8;
      let _p10 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((10 : ℝ) * ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
          _p9;
      let _p11 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((↑(Params.q p) : ℝ) *
              (chunkStart p u i *
                  ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                (8 : ℝ))))
          _p10;
      let _p12 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p11;
      let _p13 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            (chunkStart p u i *
                ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
              (8 : ℝ)⁻¹))
          _p12;
      let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (l * s)) _p13;
      let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true l) _p14;
      let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true s) _p15;
      let _p17 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p16;
      let _p18 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1)) _p17;
      let _p19 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1))
          _p18;
      let _p20 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            (chunkStart p u i *
              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
          _p19;
      let _p21 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
          _p20;
      let _p22 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8))
          _p21;
      let _p23 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
          _p22;
      let _p24 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
          _p23;
      let _p25 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
          _p24;
      let _p26 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
          _p25;
      let _p27 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (chunkStart p u i)) _p26;
      let _p28 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
          _p27;
      let _p29 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1))
          _p28;
      let _p30 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
          _p29;
      let _p31 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) _p30;
      let _p32 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
          _p31;
      let _p33 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
          _p32;
      let _p34 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))) _p33;
      let _p35 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
          _p34;
      let _p36 := Transcendence.Arith.Scl.Pack.full _p35;
      let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
      let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
      let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
      let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
      let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
      let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
      let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
      let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
      let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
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
      let _p60 := Transcendence.Arith.Scl.Pack.atomM _p59;
      let _p61 := Transcendence.Arith.Scl.Pack.tail _p59;
      let _p62 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
      let _p63 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p62;
      let _p64 := Transcendence.Arith.Scl.Pack.full _p63;
      let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
      let _p66 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (chunkStart p u i * ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
          (Transcendence.Arith.Scl.Pack.nilB (nat_lit 36));
      let _p67 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (chunkStart p u i *
              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
            (8 : ℝ)⁻¹)
          _p66;
      let _p68 := Transcendence.Arith.Scl.Pack.full _p67;
      let _p69 := Transcendence.Arith.Scl.Pack.tail _p68;
      let _p70 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (chunkStart p u i) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 72));
      let _p71 := Transcendence.Arith.Scl.Pack.Slots.cons l _p70;
      let _p72 := Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * chunkStart p u i) _p71;
      let _p73 := Transcendence.Arith.Scl.Pack.full _p72;
      let _p74 := Transcendence.Arith.Scl.Pack.tail _p73;
      let _p75 := Transcendence.Arith.Scl.Pack.tail _p74;
      let _p76 := Transcendence.Arith.Scl.Pack.atomM _p75;
      let _p77 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
      let _p78 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) * (↑(Params.q p) : ℝ)) _p77;
      let _p79 := Transcendence.Arith.Scl.Pack.full _p78;
      let _p80 := Transcendence.Arith.Scl.Pack.tail _p79;
      let _p81 :=
        Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
          (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
      let _p82 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) _p81;
      let _p83 := Transcendence.Arith.Scl.Pack.full _p82;
      let _p84 := Transcendence.Arith.Scl.Pack.tail _p83;
      let _p85 := Transcendence.Arith.Scl.Pack.tail _p61;
      let _p86 := Transcendence.Arith.Scl.Pack.tail _p85;
      let _p87 := Transcendence.Arith.Scl.Pack.tail _p86;
      let _p88 := Transcendence.Arith.Scl.Pack.tail _p87;
      let _p89 := Transcendence.Arith.Scl.Pack.tail _p88;
      let _p90 := Transcendence.Arith.Scl.Pack.tail _p89;
      let _p91 := Transcendence.Arith.Scl.Pack.tail _p90;
      let _p92 := Transcendence.Arith.Scl.Pack.tail _p91;
      let _p93 := Transcendence.Arith.Scl.Pack.tail _p92;
      let _p94 := Transcendence.Arith.Scl.Pack.tail _p93;
      let _p95 := Transcendence.Arith.Scl.Pack.tail _p94;
      let _p96 := Transcendence.Arith.Scl.Pack.atomP _p94;
      let _p97 := Transcendence.Arith.Scl.Pack.atomP _p42;
      let _p98 := Transcendence.Arith.Scl.Pack.atomP _p39;
      let _p99 := Transcendence.Arith.Scl.Pack.atomM _p39;
      let _p100 := Transcendence.Arith.Scl.Pack.atomP _p36;
      let _p101 := Transcendence.Arith.Scl.Pack.atomP _p59;
      let _p102 := Transcendence.Arith.Scl.Pack.atomP _p38;
      let _p103 :=
        Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
          (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
      let _p104 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          ((10 : ℝ) * ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹) _p103;
      let _p105 := Transcendence.Arith.Scl.Pack.full _p104;
      let _p106 := Transcendence.Arith.Scl.Pack.tail _p105;
      let _p107 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
          (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
      let _p108 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (4 : ℝ)⁻¹) _p107;
      let _p109 := Transcendence.Arith.Scl.Pack.full _p108;
      let _p110 := Transcendence.Arith.Scl.Pack.tail _p109;
      let _p111 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (chunkStart p u i) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 132));
      let _p112 := Transcendence.Arith.Scl.Pack.Slots.cons l _p111;
      let _p113 := Transcendence.Arith.Scl.Pack.Slots.cons ((16 : ℝ) * chunkStart p u i) _p112;
      let _p114 := Transcendence.Arith.Scl.Pack.full _p113;
      let _p115 := Transcendence.Arith.Scl.Pack.tail _p114;
      let _p116 := Transcendence.Arith.Scl.Pack.atomM _p115;
      let _p117 := Transcendence.Arith.Scl.Pack.tail _p115;
      Transcendence.Arith.Scl.Pack.finish
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true
                          (chunkStart p u i *
                              ((1 : ℝ) /
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                            (8 : ℝ)⁻¹)))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.q p) : ℝ) *
                          (chunkStart p u i *
                              ((1 : ℝ) /
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                            (8 : ℝ))))
                      (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true
                          (chunkStart p u i *
                              ((1 : ℝ) /
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                            (8 : ℝ)⁻¹))
                        _p60 (Transcendence.Arith.Scl.Pack.atomM _p58))
                      (Transcendence.Arith.Scl.Pack.atomP _p61)
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.q p) : ℝ)
                                                (chunkStart p u i *
                                                    ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                                  (8 : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.q p) : ℝ)
                              (chunkStart p u i *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                (8 : ℝ))).1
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
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (chunkStart p u i *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              (8 : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p67))
                            (Transcendence.Arith.Scl.Pack.atomM _p68) (nat_lit 7)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (chunkStart p u i *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                                (Transcendence.Arith.Scl.Pack.atomP _p69)
                                ((Transcendence.Arith.Scl.Rules.mul_rules true (chunkStart p u i)
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).1
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (chunkStart p u i)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p72)) _p76
                                    (nat_lit 14)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l _p76
                                        (Transcendence.Arith.Scl.Pack.atomP _p74) hi)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i)
                                          (Transcendence.Arith.Scl.Pack.atomM _p74)
                                          (Transcendence.Arith.Scl.Pack.atomP _p73) hi')
                                        (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                                          (Transcendence.Arith.Scl.Pack.atomM _p73)
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                            (Transcendence.Arith.Scl.Pack.atomP _p75))
                                          (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i)
                                            (chunkStart p u i) false (nat_lit 16) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false
                                              (nat_lit 16) (nat_lit 1)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((Transcendence.Arith.Scl.Rules.inv_rules true
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p78))
                                          (Transcendence.Arith.Scl.Pack.atomM _p79) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p78))
                                                (Transcendence.Arith.Scl.Pack.atomP _p80)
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
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                                (Transcendence.Arith.Scl.Pack.atomM _p80))
                                              (Transcendence.Arith.Scl.Pack.atomP _p79)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false (nat_lit 10)
                                                (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                  false (nat_lit 10) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                          ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                                (↑(Params.B p) : ℝ)).1
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p83)
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                        (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                          ((Transcendence.Arith.Scl.Rules.npowLit true
                                                                  (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                                                            (Transcendence.Arith.Scl.chainSW
                                                              Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                              (↑(Params.B p) : ℝ)
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  (↑(1000000 : ℕ) : ℝ)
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
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 1000000) (1 : ℝ))
                                                                      (↑(1000000 : ℕ) : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 1000000)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                        (nat_lit 1000000) (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (1000000 : ℕ)))))
                                                                  (Eq.refl true))
                                                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                                  (Params.q p) (Params.lower p).1))
                                                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p)
                                                                (Params.B p) (Params.lower p).2.1)))
                                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                                            (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                            (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p)
                                                              (500 : ℕ))))
                                                        (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                          (Params.m p) (Params.lower p).2.2.1))))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                      (↑(Params.m p) : ℝ))
                                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p83))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p84)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                      (nat_lit 4) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                                (Eq.refl true))
                                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                                  (Params.lower p).1))
                                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                (Params.lower p).2.1)))
                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                            (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p)
                                              (Params.B p))))))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        false (nat_lit 1) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                          false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (chunkStart p u i *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                  (chunkStart p u i *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    (8 : ℝ)⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p69)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8)
                                  (Transcendence.Arith.Scl.Pack.atomP _p68))
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  (chunkStart p u i *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    (8 : ℝ)⁻¹)
                                  (chunkStart p u i *
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                  false (nat_lit 1) (nat_lit 7)
                                  (Transcendence.Arith.Scl.Rules.Scale.right
                                    (chunkStart p u i *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                    (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                                    (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))))))
                            (Eq.refl true))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 209)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p35))
                      (Transcendence.Arith.Scl.Pack.atomP _p95) Transcendence.Arith.Scl.Rules.one_rule)))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 209)
                    (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p95) _p96
                      (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                        false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.L true
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                      (Transcendence.Arith.Scl.Pack.atomM _p48) (Transcendence.Arith.Scl.Pack.atomP _p43)
                      (Transcendence.Arith.Scl.Rules.compareEq true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                        (Transcendence.Arith.Scl.Rules.Scale.linear
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                          (nat_lit 1) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                            (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.neg
                        (Transcendence.Arith.Scl.Rules.L true
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      (Transcendence.Arith.Scl.Pack.negM
                        (Transcendence.Arith.Scl.Rules.L true
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                        (Transcendence.Arith.Scl.Pack.atomP _p47))
                      (Transcendence.Arith.Scl.Pack.atomP _p48)
                      (Transcendence.Arith.Scl.Rules.inv_rules true
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).1))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      (Transcendence.Arith.Scl.RealTerm.neg
                        (Transcendence.Arith.Scl.Rules.L true
                          ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p46) (Transcendence.Arith.Scl.Pack.atomM _p45)
                      (Transcendence.Arith.Scl.Rules.inv_rules true
                          ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).1)))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.neg
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8))
                      (Transcendence.Arith.Scl.Pack.negM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1)) _p97)
                      (Transcendence.Arith.Scl.Pack.atomP _p49)
                      (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 8))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p42) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p98)
                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 8) (nat_lit 3) (nat_lit 2)
                        (Eq.refl true)))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.atomM _p40) (Transcendence.Arith.Scl.Pack.atomP _p37)
                      (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 383)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p99 _p96
                      (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p38)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p98) _p100)
                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1) (nat_lit 2)
                        (nat_lit 5) (Eq.refl true) (Eq.refl true))))
                  (Transcendence.Arith.Scl.Pack.ofLE
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                      (Transcendence.Arith.Scl.Pack.atomM _p94))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p100)
                    (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                        (nat_lit 595) (Eq.refl true) (Eq.refl true)).1)))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.atomM _p93) (Transcendence.Arith.Scl.Pack.atomP _p45)
                      (Transcendence.Arith.Scl.Rules.compareEq true
                        ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                        ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                        (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Params.q p) : ℝ)
                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                          ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                          ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                            ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                            ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))))
                          (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p37) (Transcendence.Arith.Scl.Pack.atomP _p92)
                      (Transcendence.Arith.Scl.Rules.compareEq true
                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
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
                          (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p)))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p90) (Transcendence.Arith.Scl.Pack.atomP _p93)
                      (Transcendence.Arith.Scl.Rules.compareEq true
                        ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                        ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                        (Transcendence.Arith.Scl.Monomial.Proof.dist ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ))
                          (↑((4 : ℕ) * Params.m p) : ℝ) ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                          ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                          ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.join
                            ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * (↑((4 : ℕ) * Params.m p) : ℝ))
                            ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                            ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                            (Transcendence.Arith.Scl.Monomial.Proof.merge ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ))
                              (↑((4 : ℕ) * Params.m p) : ℝ) ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * (1 : ℝ)))
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                              ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                              (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                ((↑(Params.q p) : ℝ) * (1 : ℝ)) ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                                (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ) (1 : ℝ)
                                  ((↑(Params.B p) : ℝ) * (1 : ℝ)) ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                  (Transcendence.Arith.Scl.Monomial.Proof.left ((↑(Params.B p) : ℝ) * (1 : ℝ)))))
                              (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                              (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ)
                                ((↑(Params.B p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.B p) : ℝ) (1 : ℝ)
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                  (Transcendence.Arith.Scl.Monomial.Proof.left
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))))
                            (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.q p) : ℝ)
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)) ((↑(Params.q p) : ℝ) * (1 : ℝ))
                              ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                              ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                              (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.q p) : ℝ))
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
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))
                              (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ) (1 : ℝ)
                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.left
                                  ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))))
                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                            ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                          (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                        (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p53) (Transcendence.Arith.Scl.Pack.atomP _p88)
                        (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                        (Transcendence.Arith.Scl.Pack.addM
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6) _p99)
                          (Transcendence.Arith.Scl.Pack.atomM _p50))
                        (Transcendence.Arith.Scl.Pack.atomP _p53)
                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                          (nat_lit 15625) (Eq.refl true) (Eq.refl true)))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p52) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p98)
                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 16) (nat_lit 4) (nat_lit 2)
                        (Eq.refl true))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6)
                        (Transcendence.Arith.Scl.Pack.atomM _p36))
                      (Transcendence.Arith.Scl.Pack.atomP _p50)
                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p88) _p101
                      (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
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
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                (Transcendence.Arith.Scl.Pack.atomM _p65))
                              (Transcendence.Arith.Scl.Pack.atomP _p64)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                          (Eq.refl true)))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.addP _p101 _p102)
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 10)
                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                            (Eq.refl true)).1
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
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p65))
                                (Transcendence.Arith.Scl.Pack.atomP _p64)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p60
                        (Transcendence.Arith.Scl.Pack.atomM _p54))
                      (Transcendence.Arith.Scl.Pack.atomP _p89)
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.q p) : ℝ)
                                                (↑(Params.B p) : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)).1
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
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p92)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p54)
                        (Transcendence.Arith.Scl.Pack.atomP _p91))
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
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
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p82))
                            (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.m p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p82))
                                  (Transcendence.Arith.Scl.Pack.atomP _p83)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                      ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                              (Eq.refl true)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                              (Params.lower p).1))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                            (Params.lower p).2.1)))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                    (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                      (Params.lower p).2.2.1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomM _p83))
                                (Transcendence.Arith.Scl.Pack.atomP _p84)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                    (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                            (Eq.refl true)))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ)))
                        (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Pack.addM
                        (Transcendence.Arith.Scl.Rules.L true ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ)))
                        (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                        (Transcendence.Arith.Scl.Pack.atomM _p89) (Transcendence.Arith.Scl.Pack.atomM _p91))
                      (Transcendence.Arith.Scl.Pack.atomP _p90)
                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ))
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ))
                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)).1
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
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                              (↑(Params.B p) : ℝ)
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
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p82))
                            (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.m p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p82))
                                  (Transcendence.Arith.Scl.Pack.atomP _p83)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                      ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                              (Eq.refl true)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                              (Params.lower p).1))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                            (Params.lower p).2.1)))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                    (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                      (Params.lower p).2.2.1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomM _p83))
                                (Transcendence.Arith.Scl.Pack.atomP _p84)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                    (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                            (Eq.refl true))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                        (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.atomM _p47)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p41)
                        (Transcendence.Arith.Scl.Pack.atomP _p40))
                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p78))
                            (Transcendence.Arith.Scl.Pack.atomM _p79) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p78))
                                  (Transcendence.Arith.Scl.Pack.atomP _p80)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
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
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.lower p).1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                  (Transcendence.Arith.Scl.Pack.atomM _p80))
                                (Transcendence.Arith.Scl.Pack.atomP _p79)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                  (↑(Params.B p) : ℝ)).1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p82))
                                  (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p82))
                                        (Transcendence.Arith.Scl.Pack.atomP _p83)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                    (Eq.refl true)).2.1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                  (Params.lower p).2.1)))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                            (Params.lower p).2.2.1))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                        (Transcendence.Arith.Scl.Pack.atomM _p83))
                                      (Transcendence.Arith.Scl.Pack.atomP _p84)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                          false (nat_lit 4) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                (↑(Params.B p) : ℝ)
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
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                              (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((10 : ℝ) * ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true
                          ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p85)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p46) _p102)
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true
                            ((10 : ℝ) * ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false (nat_lit 10)
                            (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ)
                              ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false (nat_lit 10)
                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                            (Eq.refl true)).1
                        ((Transcendence.Arith.Scl.Rules.inv_rules true
                                ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                            ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                              ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                              ((Transcendence.Arith.Scl.Rules.mul_rules true ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ))
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
                                ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.q p) : ℝ)
                                      (↑(Params.B p) : ℝ)).1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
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
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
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
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                              false (nat_lit 1000000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                        (Params.lower p).1))
                                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                      (Params.lower p).2.1)))
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p82))
                                  (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p82))
                                        (Transcendence.Arith.Scl.Pack.atomP _p83)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                    (Eq.refl true)).2.1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                  (Params.lower p).2.1)))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                            (Params.lower p).2.2.1))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                        (Transcendence.Arith.Scl.Pack.atomM _p83))
                                      (Transcendence.Arith.Scl.Pack.atomP _p84)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                          false (nat_lit 4) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                  (Eq.refl true)))
                              (Transcendence.Arith.Scl.RealTerm.eqGe
                                ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.dist ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ))
                                  (↑((4 : ℕ) * Params.m p) : ℝ) ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                  ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.join
                                    ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * (↑((4 : ℕ) * Params.m p) : ℝ))
                                    ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                    ((↑(Params.q p) : ℝ) *
                                      ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                                    (Transcendence.Arith.Scl.Monomial.Proof.merge
                                      ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                      ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * (1 : ℝ)))
                                      ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                      ((↑(Params.q p) : ℝ) *
                                        ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.q p) : ℝ)
                                        (↑(Params.B p) : ℝ) ((↑(Params.q p) : ℝ) * (1 : ℝ))
                                        ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                        ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ) (1 : ℝ)
                                          ((↑(Params.B p) : ℝ) * (1 : ℝ)) ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.left
                                            ((↑(Params.B p) : ℝ) * (1 : ℝ)))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ)
                                        ((↑(Params.B p) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                        ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.B p) : ℝ) (1 : ℝ)
                                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.left
                                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))))
                                    (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.q p) : ℝ)
                                      ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                      ((↑(Params.q p) : ℝ) * (1 : ℝ))
                                      ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                      ((↑(Params.q p) : ℝ) *
                                        ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.q p) : ℝ))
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
                                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ) (1 : ℝ)
                                        ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                        ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.left
                                          ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) *
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                                  (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p)))))
                            (Transcendence.Arith.Scl.RealTerm.eqGe
                              ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                              ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Params.q p) : ℝ)
                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                                ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                  ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                  ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))))
                                (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((8 : ℝ) * ((10 : ℝ) / ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true
                          ((10 : ℝ) * ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p86)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p85) _p97)
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true
                            ((8 : ℝ) * ((10 : ℝ) / ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                            ((10 : ℝ) / ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) false
                            (nat_lit 8) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.left (8 : ℝ)
                              ((10 : ℝ) / ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) false
                              (nat_lit 8) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))
                            (Eq.refl true)).1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) * ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p104))
                          (Transcendence.Arith.Scl.Pack.atomM _p105) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p104))
                                (Transcendence.Arith.Scl.Pack.atomP _p106)
                                ((Transcendence.Arith.Scl.Rules.inv_rules true
                                        ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                    ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) *
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                                      ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true
                                            ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ))
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.q p) : ℝ)
                                              (↑(Params.B p) : ℝ)).1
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
                                              (Params.lower p).1))
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                                (Params.lower p).1))
                                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                              (Params.lower p).2.1)))
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p82))
                                          (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                (Transcendence.Arith.Scl.Pack.atomP _p83)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                    ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                            (500 : ℕ) (Eq.refl true)).2.1
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                        (↑(Params.B p) : ℝ)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                          (↑(Params.q p) : ℝ)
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
                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                  (nat_lit 1000000) (1 : ℝ))
                                                                (↑(1000000 : ℕ) : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                  (nat_lit 1000000)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                  (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                                  (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                    (1000000 : ℕ)))))
                                                            (Eq.refl true))
                                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                            (Params.lower p).1))
                                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                          (Params.lower p).2.1)))
                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                      (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                                  (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                    (Params.m p) (Params.lower p).2.2.1))))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                                (Transcendence.Arith.Scl.Pack.atomM _p83))
                                              (Transcendence.Arith.Scl.Pack.atomP _p84)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                (nat_lit 4) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                  (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                          (Eq.refl true)))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                        ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                        ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) *
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.dist
                                          ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                          ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) *
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.join
                                            ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) * (↑((4 : ℕ) * Params.m p) : ℝ))
                                            ((↑(Params.q p) : ℝ) *
                                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                            ((↑(Params.q p) : ℝ) *
                                              ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.merge
                                              ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                              ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * (1 : ℝ)))
                                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                              ((↑(Params.q p) : ℝ) *
                                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.q p) : ℝ)
                                                (↑(Params.B p) : ℝ) ((↑(Params.q p) : ℝ) * (1 : ℝ))
                                                ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                                ((↑(Params.q p) : ℝ) * ((↑(Params.B p) : ℝ) * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.q p) : ℝ))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ)
                                                  (1 : ℝ) ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                                  ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.left
                                                    ((↑(Params.B p) : ℝ) * (1 : ℝ)))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.single
                                                (↑((4 : ℕ) * Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ)
                                                ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                                ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.B p) : ℝ)
                                                  (1 : ℝ) ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.left
                                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(Params.q p) : ℝ)
                                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                              ((↑(Params.q p) : ℝ) * (1 : ℝ))
                                              ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                              ((↑(Params.q p) : ℝ) *
                                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.q p) : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge
                                                (↑((4 : ℕ) * Params.m p) : ℝ) (↑(Params.B p) : ℝ)
                                                ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                                ((↑(Params.B p) : ℝ) * (1 : ℝ))
                                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  (↑((4 : ℕ) * Params.m p) : ℝ))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (↑(Params.B p) : ℝ))
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeR (↑(Params.B p) : ℝ)
                                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)) (1 : ℝ)
                                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.right
                                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.takeL (↑(Params.q p) : ℝ) (1 : ℝ)
                                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                                ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.left
                                                  ((↑(Params.B p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            ((↑(Params.q p) : ℝ) * (↑(Params.B p) : ℝ) *
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                                          (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p)))))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                      ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                                      ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Params.q p) : ℝ)
                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                        ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                                        ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                          ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                          ((↑(Params.q p) : ℝ) * ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))))
                                        (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p)
                                          (Params.B p))))))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((10 : ℝ) * ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              (Transcendence.Arith.Scl.Pack.scaleM
                                ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ (nat_lit 10)
                                (Transcendence.Arith.Scl.Pack.atomM _p106))
                              (Transcendence.Arith.Scl.Pack.atomP _p105)
                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                ((10 : ℝ) * ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false (nat_lit 10)
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ)
                                  ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true s)
                      (Transcendence.Arith.Scl.Rules.L true
                        ((8 : ℝ) * ((10 : ℝ) / ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                      (Transcendence.Arith.Scl.Pack.atomM _p55) (Transcendence.Arith.Scl.Pack.atomP _p86)
                      (Transcendence.Arith.Scl.liftLe true s
                        ((8 : ℝ) * ((10 : ℝ) / ((↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))) hs'
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (4 : ℝ)⁻¹)
                          s
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (4 : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p108))
                            (Transcendence.Arith.Scl.Pack.atomM _p109) (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p108))
                                (Transcendence.Arith.Scl.Pack.atomP _p110)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((Transcendence.Arith.Scl.Rules.inv_rules true
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p78))
                                        (Transcendence.Arith.Scl.Pack.atomM _p79) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.q p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p78))
                                              (Transcendence.Arith.Scl.Pack.atomP _p80)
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
                                                  (Params.lower p).1))))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                              (Transcendence.Arith.Scl.Pack.atomM _p80))
                                            (Transcendence.Arith.Scl.Pack.atomP _p79)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                false (nat_lit 10) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                              (↑(Params.B p) : ℝ)).1
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p82))
                                              (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p83)
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                        (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                                (500 : ℕ) (Eq.refl true)).2.1
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                            (↑(Params.B p) : ℝ)
                                                            (Transcendence.Arith.Scl.chainSW
                                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                              (↑(Params.q p) : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                (↑(1000000 : ℕ) : ℝ)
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
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 1000000) (1 : ℝ))
                                                                    (↑(1000000 : ℕ) : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                      (nat_lit 1000000)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                      (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                      (nat_lit 1000000) (nat_lit 0)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (1000000 : ℕ)))))
                                                                (Eq.refl true))
                                                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                                (Params.q p) (Params.lower p).1))
                                                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p)
                                                              (Params.B p) (Params.lower p).2.1)))
                                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p)
                                                            (500 : ℕ))))
                                                      (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                        (Params.m p) (Params.lower p).2.2.1))))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                    (↑(Params.m p) : ℝ))
                                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p83))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p84)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                    (nat_lit 4) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                      (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                              (Eq.refl true))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                                (Params.lower p).1))
                                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                              (Params.lower p).2.1)))
                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                          (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p)
                                            (Params.B p))))))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      false (nat_lit 1) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                    (4 : ℝ)⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p110)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomP _p109))
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                    (4 : ℝ)⁻¹)
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                  false (nat_lit 1) (nat_lit 3)
                                  (Transcendence.Arith.Scl.Rules.Scale.right
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                    (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                                    (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                            (Eq.refl true))
                          hs))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true l)
                      (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) * chunkStart p u i))
                      (Transcendence.Arith.Scl.Pack.atomM _p56) (Transcendence.Arith.Scl.Pack.atomP _p87)
                      (Transcendence.Arith.Scl.liftLt true l ((16 : ℝ) * chunkStart p u i) hi'
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero l
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p113)) _p116
                          (nat_lit 14)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l
                                (Transcendence.Arith.Scl.Pack.atomM _p117) (Transcendence.Arith.Scl.Pack.atomP _p115)
                                hi))
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i) _p116
                                (Transcendence.Arith.Scl.Pack.atomP _p114) hi')
                              (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                                (Transcendence.Arith.Scl.Pack.atomM _p114)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                  (Transcendence.Arith.Scl.Pack.atomP _p117))
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i)
                                  (chunkStart p u i) false (nat_lit 16) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false
                                    (nat_lit 16) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                          (Eq.refl true)))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) * chunkStart p u i))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (chunkStart p u i))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p87)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p44)
                        (Transcendence.Arith.Scl.Pack.atomP _p52))
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true ((16 : ℝ) * chunkStart p u i) (chunkStart p u i)
                            false (nat_lit 16) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false (nat_lit 16)
                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))
                            (Eq.refl true)).1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (chunkStart p u i)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p72)) _p76
                          (nat_lit 14)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l _p76
                              (Transcendence.Arith.Scl.Pack.atomP _p74) hi)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i)
                                (Transcendence.Arith.Scl.Pack.atomM _p74) (Transcendence.Arith.Scl.Pack.atomP _p73) hi')
                              (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                                (Transcendence.Arith.Scl.Pack.atomM _p73)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                  (Transcendence.Arith.Scl.Pack.atomP _p75))
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i)
                                  (chunkStart p u i) false (nat_lit 16) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false
                                    (nat_lit 16) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                          (Eq.refl true)))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (l * s))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true l)
                        (Transcendence.Arith.Scl.Rules.L true s))
                      (Transcendence.Arith.Scl.Pack.atomM _p57)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p56)
                        (Transcendence.Arith.Scl.Pack.atomP _p55))
                      ((Transcendence.Arith.Scl.Rules.mul_rules true l s).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true l s).1
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero l
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p113)) _p116
                            (nat_lit 14)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l
                                  (Transcendence.Arith.Scl.Pack.atomM _p117) (Transcendence.Arith.Scl.Pack.atomP _p115)
                                  hi))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i) _p116
                                  (Transcendence.Arith.Scl.Pack.atomP _p114) hi')
                                (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                                  (Transcendence.Arith.Scl.Pack.atomM _p114)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                    (Transcendence.Arith.Scl.Pack.atomP _p117))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i)
                                    (chunkStart p u i) false (nat_lit 16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false
                                      (nat_lit 16) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (4 : ℝ)⁻¹)
                            s
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (4 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p108))
                              (Transcendence.Arith.Scl.Pack.atomM _p109) (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p108))
                                  (Transcendence.Arith.Scl.Pack.atomP _p110)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((Transcendence.Arith.Scl.Rules.inv_rules true
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p78))
                                          (Transcendence.Arith.Scl.Pack.atomM _p79) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p78))
                                                (Transcendence.Arith.Scl.Pack.atomP _p80)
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
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                                (Transcendence.Arith.Scl.Pack.atomM _p80))
                                              (Transcendence.Arith.Scl.Pack.atomP _p79)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false (nat_lit 10)
                                                (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                  false (nat_lit 10) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                          ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                                (↑(Params.B p) : ℝ)).1
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p83)
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                        (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                          ((Transcendence.Arith.Scl.Rules.npowLit true
                                                                  (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                                                            (Transcendence.Arith.Scl.chainSW
                                                              Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                              (↑(Params.B p) : ℝ)
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  (↑(1000000 : ℕ) : ℝ)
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
                                                                      (Transcendence.Arith.Scl.RealTerm.scale
                                                                        (nat_lit 1000000) (1 : ℝ))
                                                                      (↑(1000000 : ℕ) : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                        (nat_lit 1000000)
                                                                        (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                        (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                        (nat_lit 1000000) (nat_lit 0)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (1000000 : ℕ)))))
                                                                  (Eq.refl true))
                                                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                                  (Params.q p) (Params.lower p).1))
                                                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p)
                                                                (Params.B p) (Params.lower p).2.1)))
                                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                                            (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                            (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p)
                                                              (500 : ℕ))))
                                                        (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                          (Params.m p) (Params.lower p).2.2.1))))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                      (↑(Params.m p) : ℝ))
                                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p83))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p84)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                      (nat_lit 4) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                                (Eq.refl true))
                                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                                  (Params.lower p).1))
                                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                (Params.lower p).2.1)))
                                          (Transcendence.Arith.Scl.RealTerm.eqGe
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                            (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p)
                                              (Params.B p))))))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        false (nat_lit 1) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                          false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                      (4 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Pack.atomM _p110)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                    (Transcendence.Arith.Scl.Pack.atomP _p109))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                      (4 : ℝ)⁻¹)
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                    false (nat_lit 1) (nat_lit 3)
                                    (Transcendence.Arith.Scl.Rules.Scale.right
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                      (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                              (Eq.refl true))
                            hs))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true
                          (chunkStart p u i *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8)))
                      (Transcendence.Arith.Scl.Rules.L true
                        (chunkStart p u i *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                          (8 : ℝ)⁻¹))
                      (Transcendence.Arith.Scl.Pack.addM
                        (Transcendence.Arith.Scl.Rules.L true
                          (chunkStart p u i *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8))
                        (Transcendence.Arith.Scl.Pack.atomM _p51) (Transcendence.Arith.Scl.Pack.atomM _p49))
                      (Transcendence.Arith.Scl.Pack.atomP _p58)
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true
                            (chunkStart p u i *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              (8 : ℝ)⁻¹)
                            (chunkStart p u i *
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                            false (nat_lit 1) (nat_lit 8)
                            (Transcendence.Arith.Scl.Rules.Scale.right
                              (chunkStart p u i *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                              (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8))))
                            (Eq.refl true)).1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (chunkStart p u i)
                              ((1 : ℝ) /
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).1
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (chunkStart p u i)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p72)) _p76
                            (nat_lit 14)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l _p76
                                (Transcendence.Arith.Scl.Pack.atomP _p74) hi)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i)
                                  (Transcendence.Arith.Scl.Pack.atomM _p74) (Transcendence.Arith.Scl.Pack.atomP _p73)
                                  hi')
                                (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                                  (Transcendence.Arith.Scl.Pack.atomM _p73)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                    (Transcendence.Arith.Scl.Pack.atomP _p75))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i)
                                    (chunkStart p u i) false (nat_lit 16) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false
                                      (nat_lit 16) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((Transcendence.Arith.Scl.Rules.inv_rules true
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                              ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p78))
                                  (Transcendence.Arith.Scl.Pack.atomM _p79) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p78))
                                        (Transcendence.Arith.Scl.Pack.atomP _p80)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p63))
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
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.lower p).1))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                        (Transcendence.Arith.Scl.Pack.atomM _p80))
                                      (Transcendence.Arith.Scl.Pack.atomP _p79)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                          (nat_lit 10) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                        (↑(Params.B p) : ℝ)).1
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p82))
                                        (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.m p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p82))
                                              (Transcendence.Arith.Scl.Pack.atomP _p83)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                  ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                          (500 : ℕ) (Eq.refl true)).2.1
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                      (↑(Params.B p) : ℝ)
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                        (↑(Params.q p) : ℝ)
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
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                                (1 : ℝ))
                                                              (↑(1000000 : ℕ) : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                (nat_lit 1000000)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                                (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                  (1000000 : ℕ)))))
                                                          (Eq.refl true))
                                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                          (Params.lower p).1))
                                                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                        (Params.lower p).2.1)))
                                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                  (Params.m p) (Params.lower p).2.2.1))))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                              (Transcendence.Arith.Scl.Pack.atomM _p83))
                                            (Transcendence.Arith.Scl.Pack.atomP _p84)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                              (nat_lit 4) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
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
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                false (nat_lit 1000000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                          (Params.lower p).1))
                                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                        (Params.lower p).2.1)))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                    (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                            (Transcendence.Arith.Scl.RealTerm.eqGe
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                (nat_lit 1) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (chunkStart p u i))
                          (Transcendence.Arith.Scl.Rules.L true
                            ((1 : ℝ) *
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)))
                        (Transcendence.Arith.Scl.Rules.L true
                          (chunkStart p u i *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                        (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (chunkStart p u i))
                          (Transcendence.Arith.Scl.Rules.L true
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                          (Transcendence.Arith.Scl.Pack.atomM _p44) (Transcendence.Arith.Scl.Pack.atomM _p43))
                        (Transcendence.Arith.Scl.Pack.atomP _p51)
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (chunkStart p u i)
                                                  ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) :
                                                        ℝ)))).2.2.2.2.2.2.2.2.2.2.1
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (chunkStart p u i)
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (chunkStart p u i)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p72)) _p76
                              (nat_lit 14)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l _p76
                                  (Transcendence.Arith.Scl.Pack.atomP _p74) hi)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i)
                                    (Transcendence.Arith.Scl.Pack.atomM _p74) (Transcendence.Arith.Scl.Pack.atomP _p73)
                                    hi')
                                  (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                                    (Transcendence.Arith.Scl.Pack.atomM _p73)
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                      (Transcendence.Arith.Scl.Pack.atomP _p75))
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i)
                                      (chunkStart p u i) false (nat_lit 16) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i) false
                                        (nat_lit 16) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((Transcendence.Arith.Scl.Rules.inv_rules true
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p78))
                                    (Transcendence.Arith.Scl.Pack.atomM _p79) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p78))
                                          (Transcendence.Arith.Scl.Pack.atomP _p80)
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
                                              (Params.lower p).1))))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                          (Transcendence.Arith.Scl.Pack.atomM _p80))
                                        (Transcendence.Arith.Scl.Pack.atomP _p79)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                            (nat_lit 10) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                          (↑(Params.B p) : ℝ)).1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p82))
                                          (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                (Transcendence.Arith.Scl.Pack.atomP _p83)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                    ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                            (500 : ℕ) (Eq.refl true)).2.1
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                        (↑(Params.B p) : ℝ)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                          (↑(Params.q p) : ℝ)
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
                                                                (Transcendence.Arith.Scl.RealTerm.scale
                                                                  (nat_lit 1000000) (1 : ℝ))
                                                                (↑(1000000 : ℕ) : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                  (nat_lit 1000000)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                  (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                                  (nat_lit 0)
                                                                  (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                    (1000000 : ℕ)))))
                                                            (Eq.refl true))
                                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                            (Params.lower p).1))
                                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                          (Params.lower p).2.1)))
                                                    (Transcendence.Arith.Scl.RealTerm.eqGe
                                                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                      (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                                  (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                    (Params.m p) (Params.lower p).2.2.1))))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                                (Transcendence.Arith.Scl.Pack.atomM _p83))
                                              (Transcendence.Arith.Scl.Pack.atomP _p84)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                (nat_lit 4) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                  (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p63))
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
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.lower p).1))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                          (Params.lower p).2.1)))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                      ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                      (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                              (Transcendence.Arith.Scl.RealTerm.eqGe
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                  (nat_lit 1) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true
                          ((↑(Params.q p) : ℝ) *
                            (chunkStart p u i *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                              (8 : ℝ))))
                        (Transcendence.Arith.Scl.Rules.L true (l * s)) (Transcendence.Arith.Scl.Pack.atomM _p61)
                        (Transcendence.Arith.Scl.Pack.atomP _p57)
                        (Transcendence.Arith.Scl.liftLe true
                          ((↑(Params.q p) : ℝ) *
                            (chunkStart p u i *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                              (8 : ℝ)))
                          (l * s)
                          (Transcendence.Arith.Scl.Asym.realNLt (l * s)
                            ((↑(Params.q p) : ℝ) *
                              (chunkStart p u i *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                (8 : ℝ)))
                            h)
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.q p) : ℝ)
                                (chunkStart p u i *
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                  (8 : ℝ))).1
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
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (chunkStart p u i *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                (8 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p67))
                              (Transcendence.Arith.Scl.Pack.atomM _p68) (nat_lit 7)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (chunkStart p u i *
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p67))
                                  (Transcendence.Arith.Scl.Pack.atomP _p69)
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true (chunkStart p u i)
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).1
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (chunkStart p u i)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p72))
                                      _p76 (nat_lit 14)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.ofLE (chunkStart p u i) l _p76
                                          (Transcendence.Arith.Scl.Pack.atomP _p74) hi)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.ofLT l ((16 : ℝ) * chunkStart p u i)
                                            (Transcendence.Arith.Scl.Pack.atomM _p74)
                                            (Transcendence.Arith.Scl.Pack.atomP _p73) hi')
                                          (Transcendence.Arith.Scl.Pack.ofEq ((16 : ℝ) * chunkStart p u i)
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (chunkStart p u i))
                                            (Transcendence.Arith.Scl.Pack.atomM _p73)
                                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 16)
                                              (Transcendence.Arith.Scl.Pack.atomP _p75))
                                            (Transcendence.Arith.Scl.Rules.Scale.linear ((16 : ℝ) * chunkStart p u i)
                                              (chunkStart p u i) false (nat_lit 16) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (16 : ℝ) (chunkStart p u i)
                                                false (nat_lit 16) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((Transcendence.Arith.Scl.Rules.inv_rules true
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p78))
                                            (Transcendence.Arith.Scl.Pack.atomM _p79) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(Params.q p) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p78))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p80)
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
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                            (1 : ℝ))
                                                          (↑(1000000 : ℕ) : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                            (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                            (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                      (Eq.refl true))
                                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                      (Params.lower p).1))))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                                  (↑(Params.q p) : ℝ))
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p80))
                                                (Transcendence.Arith.Scl.Pack.atomP _p79)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false
                                                  (nat_lit 10) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                    false (nat_lit 10) (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                            ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                                  (↑(Params.B p) : ℝ)).1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p84) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p82))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p83)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                            (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                            ((Transcendence.Arith.Scl.Rules.npowLit true
                                                                    (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                                (Transcendence.Arith.Scl.chainSW
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                    (↑(1000000 : ℕ) : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p63))
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p64)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                                            (Transcendence.Arith.Scl.Pack.envOf _p63))
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p65)
                                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 1000000) (1 : ℝ))
                                                                        (↑(1000000 : ℕ) : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                          (nat_lit 1000000)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                          (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                          (nat_lit 1000000) (nat_lit 0)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                            (1000000 : ℕ)))))
                                                                    (Eq.refl true))
                                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                                    (Params.q p) (Params.lower p).1))
                                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p)
                                                                  (Params.B p) (Params.lower p).2.1)))
                                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                                              (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p)
                                                                (500 : ℕ))))
                                                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                            (Params.m p) (Params.lower p).2.2.1))))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                        (↑(Params.m p) : ℝ))
                                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ)
                                                        (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p83))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p84)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                        (nat_lit 4) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                          (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                                  (Eq.refl true))
                                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                  (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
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
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p65))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p64)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                  (Params.lower p).2.1)))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                              (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p)
                                                (Params.B p))))))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                          ((1 : ℝ) *
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                          false (nat_lit 1) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                            false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (chunkStart p u i *
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                    (chunkStart p u i *
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                      (8 : ℝ)⁻¹))
                                  (Transcendence.Arith.Scl.Pack.atomM _p69)
                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 8)
                                    (Transcendence.Arith.Scl.Pack.atomP _p68))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    (chunkStart p u i *
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                      (8 : ℝ)⁻¹)
                                    (chunkStart p u i *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                    false (nat_lit 1) (nat_lit 7)
                                    (Transcendence.Arith.Scl.Rules.Scale.right
                                      (chunkStart p u i *
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                      (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                                      (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))))))
                              (Eq.refl true))))))))))))
        (Eq.refl true))
    (Classical.byContradiction fun (h : ¬(1 : ℝ) < ((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s) ↦
      let _p0 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 291486412804));
      let _p1 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
          _p0;
      let _p2 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p1;
      let _p3 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
          _p2;
      let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p3;
      let _p5 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ))) _p4;
      let _p6 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (4 : ℝ)⁻¹))
          _p5;
      let _p7 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
          _p6;
      let _p8 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1)) _p7;
      let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s) _p8;
      let _p10 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
          _p9;
      let _p11 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
          _p10;
      let _p12 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
          _p11;
      let _p13 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s)) _p12;
      let _p14 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
          _p13;
      let _p15 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))) _p14;
      let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true s) _p15;
      let _p17 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
          _p16;
      let _p18 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p17;
      let _p19 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)) _p18;
      let _p20 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
          _p19;
      let _p21 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true
            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
          _p20;
      let _p22 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p21;
      let _p23 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p22;
      let _p24 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
          _p23;
      let _p25 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) _p24;
      let _p26 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p25;
      let _p27 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
          _p26;
      let _p28 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))) _p27;
      let _p29 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
          _p28;
      let _p30 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1))
          _p29;
      let _p31 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))) _p30;
      let _p32 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))) _p31;
      let _p33 := Transcendence.Arith.Scl.Pack.full _p32;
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
      let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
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
      let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
      let _p64 := Transcendence.Arith.Scl.Pack.tail _p63;
      let _p65 := Transcendence.Arith.Scl.Pack.tail _p64;
      let _p66 := Transcendence.Arith.Scl.Pack.atomP _p65;
      let _p67 := Transcendence.Arith.Scl.Pack.atomP _p36;
      let _p68 := Transcendence.Arith.Scl.Pack.atomP _p35;
      let _p69 := Transcendence.Arith.Scl.Pack.atomM _p61;
      let _p70 := Transcendence.Arith.Scl.Pack.atomM _p36;
      let _p71 := Transcendence.Arith.Scl.Pack.atomP _p64;
      let _p72 := Transcendence.Arith.Scl.Pack.atomM _p35;
      let _p73 := Transcendence.Arith.Scl.Pack.atomP _p39;
      let _p74 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
      let _p75 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p74;
      let _p76 := Transcendence.Arith.Scl.Pack.full _p75;
      let _p77 := Transcendence.Arith.Scl.Pack.tail _p76;
      let _p78 := Transcendence.Arith.Scl.Pack.atomM _p39;
      let _p79 := Transcendence.Arith.Scl.Pack.atomP _p47;
      let _p80 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
      let _p81 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p80;
      let _p82 := Transcendence.Arith.Scl.Pack.full _p81;
      let _p83 := Transcendence.Arith.Scl.Pack.tail _p82;
      let _p84 := Transcendence.Arith.Scl.Pack.atomP _p43;
      let _p85 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
          (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
      let _p86 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) * (4 : ℝ)⁻¹) _p85;
      let _p87 := Transcendence.Arith.Scl.Pack.full _p86;
      let _p88 := Transcendence.Arith.Scl.Pack.atomM _p87;
      let _p89 := Transcendence.Arith.Scl.Pack.tail _p87;
      let _p90 := Transcendence.Arith.Scl.Pack.atomP _p89;
      let _p91 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
      let _p92 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) * (↑(Params.q p) : ℝ)) _p91;
      let _p93 := Transcendence.Arith.Scl.Pack.full _p92;
      let _p94 := Transcendence.Arith.Scl.Pack.atomM _p93;
      let _p95 := Transcendence.Arith.Scl.Pack.tail _p93;
      let _p96 := Transcendence.Arith.Scl.Pack.atomP _p95;
      let _p97 :=
        Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
          (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
      let _p98 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) _p97;
      let _p99 := Transcendence.Arith.Scl.Pack.full _p98;
      let _p100 := Transcendence.Arith.Scl.Pack.tail _p99;
      Transcendence.Arith.Scl.Pack.finish
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.ofLE (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s) (1 : ℝ)
                    (Transcendence.Arith.Scl.Pack.atomM _p56) _p66
                    (Transcendence.Arith.Scl.Asym.realNLt (1 : ℝ) (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s)
                      h))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 25533396478)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32)) _p66
                      Transcendence.Arith.Scl.Rules.one_rule)))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 25534445055)
                    (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p65) (Transcendence.Arith.Scl.Pack.atomP _p61)
                      (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                        false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2555903)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p48) (Transcendence.Arith.Scl.Pack.atomP _p62)
                      (Transcendence.Arith.Scl.Rules.compareEq true (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2555903)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500)
                        (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                      (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                        (nat_lit 500) (Transcendence.Arith.Scl.Pack.atomM _p47))
                      (Transcendence.Arith.Scl.Pack.atomP _p48)
                      (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.2.1))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.L true
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                      (Transcendence.Arith.Scl.Pack.atomM _p45) (Transcendence.Arith.Scl.Pack.atomP _p58)
                      (Transcendence.Arith.Scl.Rules.compareEq true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                        (Transcendence.Arith.Scl.Rules.Scale.linear
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                          (nat_lit 1) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                            (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40)
                        (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)))
                      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ)))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)) (nat_lit 40)
                        (Transcendence.Arith.Scl.Pack.atomM _p46))
                      (Transcendence.Arith.Scl.Pack.atomP _p50)
                      (Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (40 : ℕ)
                              (Eq.refl true)).2.2.1))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.neg
                        (Transcendence.Arith.Scl.Rules.L true
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      (Transcendence.Arith.Scl.Pack.negM
                        (Transcendence.Arith.Scl.Rules.L true
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                        (Transcendence.Arith.Scl.Pack.atomP _p44))
                      (Transcendence.Arith.Scl.Pack.atomP _p45)
                      (Transcendence.Arith.Scl.Rules.inv_rules true
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).1)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.atomM _p40) (Transcendence.Arith.Scl.Pack.atomP _p37)
                      (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p38)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p67) _p68)
                      (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1) (nat_lit 2)
                        (nat_lit 5) (Eq.refl true) (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 7690190847)
                    (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p69 _p67
                      (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 30040831)
                    (Transcendence.Arith.Scl.Pack.ofLE
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594)
                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                        _p69)
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p68)
                      (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                          (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p37) (Transcendence.Arith.Scl.Pack.atomP _p34)
                      (Transcendence.Arith.Scl.Rules.compareEq true
                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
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
                          (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 131071)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p64) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p67)
                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2)
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1280442367)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                      (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p57) (Transcendence.Arith.Scl.Pack.atomP _p63)
                      (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                        (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1280442367)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                        (Transcendence.Arith.Scl.Pack.addM
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6) _p70)
                          (Transcendence.Arith.Scl.Pack.atomM _p53))
                        (Transcendence.Arith.Scl.Pack.atomP _p57)
                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                          (nat_lit 15625) (Eq.refl true) (Eq.refl true))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2621439)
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
                            (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3) _p70)
                          (Transcendence.Arith.Scl.Pack.atomM _p51))
                        (Transcendence.Arith.Scl.Pack.atomP _p55)
                        (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                          (nat_lit 125) (Eq.refl true) (Eq.refl true)))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.neg
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
                      (Transcendence.Arith.Scl.Pack.negM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p71)
                      (Transcendence.Arith.Scl.Pack.atomP _p54)
                      (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 4))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1280442367)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6) _p72)
                      (Transcendence.Arith.Scl.Pack.atomP _p53)
                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2621439)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3) _p72)
                      (Transcendence.Arith.Scl.Pack.atomP _p51)
                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                        (Eq.refl true))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1280442367)
                    (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p63) _p73
                      (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                          (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                (Transcendence.Arith.Scl.Pack.atomP _p77) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                (Transcendence.Arith.Scl.Pack.atomM _p77))
                              (Transcendence.Arith.Scl.Pack.atomP _p76)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                          (Eq.refl true)))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1277886463)
                    (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p78 _p79
                      (Transcendence.Arith.Scl.liftLe true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                          (↑(Params.q p) : ℝ)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                            (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                  (Transcendence.Arith.Scl.Pack.atomP _p77) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p77))
                                (Transcendence.Arith.Scl.Pack.atomP _p76)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2621439)
                    (Transcendence.Arith.Scl.Pack.ofLE
                      (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p60)
                      (Transcendence.Arith.Scl.Pack.atomP _p42)
                      (Transcendence.Arith.Scl.liftLe true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                        (Params.lower p).2.2.2
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p81))
                          (Transcendence.Arith.Scl.Pack.atomM _p82) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p81))
                                (Transcendence.Arith.Scl.Pack.atomP _p83)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                    (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p77))
                                        (Transcendence.Arith.Scl.Pack.atomP _p76)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                              ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                (Transcendence.Arith.Scl.Pack.atomM _p83))
                              (Transcendence.Arith.Scl.Pack.atomP _p82)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                  (nat_lit 1000) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                          (Eq.refl true))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p41)
                      (Transcendence.Arith.Scl.Pack.addP _p73 (Transcendence.Arith.Scl.Pack.atomP _p38))
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 10)
                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                            (Eq.refl true)).1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                          (↑(Params.q p) : ℝ)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                            (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                  (Transcendence.Arith.Scl.Pack.atomP _p77) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p77))
                                (Transcendence.Arith.Scl.Pack.atomP _p76)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2621439)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p78
                        (Transcendence.Arith.Scl.Pack.atomM _p55))
                      (Transcendence.Arith.Scl.Pack.atomP _p60)
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                              (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                            (Eq.refl true)).1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                          (↑(Params.q p) : ℝ)
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                            (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                  (Transcendence.Arith.Scl.Pack.atomP _p77) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p77))
                                (Transcendence.Arith.Scl.Pack.atomP _p76)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2555903)
                    (Transcendence.Arith.Scl.Pack.ofLE
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p62) _p84
                      (Transcendence.Arith.Scl.liftLe true (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                        (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                          (Params.lower p).2.2.1)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                          ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                              (↑(Params.B p) : ℝ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                  (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                        (Transcendence.Arith.Scl.Pack.atomP _p77)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p77))
                                      (Transcendence.Arith.Scl.Pack.atomP _p76)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                        (nat_lit 1000000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                            (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.addP _p84 _p71)
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                            (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                              (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ)))
                            (Eq.refl true)).1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                    (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                (↑(Params.B p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                    (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p77))
                                        (Transcendence.Arith.Scl.Pack.atomP _p76)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                            (Params.lower p).2.2.1))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 2621439)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
                      (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p43)
                        (Transcendence.Arith.Scl.Pack.atomM _p42))
                      (Transcendence.Arith.Scl.Pack.atomP _p46)
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                                                (Params.M p)).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                              ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                      (Eq.refl true)).2.1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                      (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p75))
                                            (Transcendence.Arith.Scl.Pack.atomP _p77)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p77))
                                          (Transcendence.Arith.Scl.Pack.atomP _p76)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                  (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                              (Params.lower p).2.2.1))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p81))
                              (Transcendence.Arith.Scl.Pack.atomM _p82) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p81))
                                    (Transcendence.Arith.Scl.Pack.atomP _p83)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                        (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p75))
                                              (Transcendence.Arith.Scl.Pack.atomP _p77)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p77))
                                            (Transcendence.Arith.Scl.Pack.atomP _p76)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                              false (nat_lit 1000000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                        (Params.lower p).1))))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                  ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p83))
                                  (Transcendence.Arith.Scl.Pack.atomP _p82)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                      (nat_lit 1000) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                              (Eq.refl true))
                            (Params.lower p).2.2.2)))))
                  (Transcendence.Arith.Scl.Pack.ofLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s)))
                    (Transcendence.Arith.Scl.RealTerm.add (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s)
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s))
                      (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p52))
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p56)
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p66))
                    ((Transcendence.Arith.Scl.Rules.log_rules true
                            (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s)).2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                                    s).2.2.2.2.1
                        (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (40 : ℕ)
                            (Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1
                        (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (4 : ℝ)⁻¹)
                          s
                          (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (4 : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86)) _p88
                            (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86)) _p90
                                (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((Transcendence.Arith.Scl.Rules.inv_rules true
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.2.2.1
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.1
                                      (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p92))
                                        _p94 (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.q p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p92))
                                              _p96 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                              (Transcendence.Arith.Scl.Pack.atomM _p95))
                                            (Transcendence.Arith.Scl.Pack.atomP _p93)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                false (nat_lit 10) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Rules.nat_rules ((4 : ℕ) * Params.m p * Params.B p)).1))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      false (nat_lit 1) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                    (4 : ℝ)⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p89)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomP _p87))
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                    (4 : ℝ)⁻¹)
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                  false (nat_lit 1) (nat_lit 3)
                                  (Transcendence.Arith.Scl.Rules.Scale.right
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                    (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                                    (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                            (Eq.refl true))
                          hs))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p34)
                      (Transcendence.Arith.Scl.Pack.addP _p79 (Transcendence.Arith.Scl.Pack.atomP _p33))
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (↑(Params.B p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                      (Transcendence.Arith.Scl.Pack.atomP _p77) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p77))
                                    (Transcendence.Arith.Scl.Pack.atomP _p76)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p98))
                            (Transcendence.Arith.Scl.Pack.atomM _p100) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.m p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p98))
                                  (Transcendence.Arith.Scl.Pack.atomP _p99)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                      ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                              (Eq.refl true)).2.1
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p75))
                                              (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                  (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                    (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                              (Eq.refl true))
                                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                              (Params.lower p).1))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                            (Params.lower p).2.1)))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                    (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                      (Params.lower p).2.2.1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomM _p99))
                                (Transcendence.Arith.Scl.Pack.atomP _p100)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                    (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                            (Eq.refl true))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                        (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.atomM _p44)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p41)
                        (Transcendence.Arith.Scl.Pack.atomP _p40))
                      ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p92)) _p94
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p92)) _p96
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                      (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p75))
                                            (Transcendence.Arith.Scl.Pack.atomP _p77)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p77))
                                          (Transcendence.Arith.Scl.Pack.atomP _p76)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.lower p).1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                  (Transcendence.Arith.Scl.Pack.atomM _p95))
                                (Transcendence.Arith.Scl.Pack.atomP _p93)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                  (↑(Params.B p) : ℝ)).1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p98))
                                  (Transcendence.Arith.Scl.Pack.atomM _p100) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.m p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p98))
                                        (Transcendence.Arith.Scl.Pack.atomP _p99)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                                    (Eq.refl true)).2.1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                  (Params.lower p).2.1)))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                            (Params.lower p).2.2.1))))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                        (Transcendence.Arith.Scl.Pack.atomM _p99))
                                      (Transcendence.Arith.Scl.Pack.atomP _p100)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                          false (nat_lit 4) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                  (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                (↑(Params.B p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                    (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p75))
                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p77))
                                        (Transcendence.Arith.Scl.Pack.atomP _p76)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                              (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4)))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                          (4 : ℝ)⁻¹))
                      (Transcendence.Arith.Scl.Pack.addM
                        (Transcendence.Arith.Scl.Rules.L true
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 4))
                        (Transcendence.Arith.Scl.Pack.atomM _p58) (Transcendence.Arith.Scl.Pack.atomM _p54))
                      (Transcendence.Arith.Scl.Pack.atomP _p59)
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (4 : ℝ)⁻¹)
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                            false (nat_lit 1) (nat_lit 4)
                            (Transcendence.Arith.Scl.Rules.Scale.right
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                              (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))
                            (Eq.refl true)).1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                          ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                          ((Transcendence.Arith.Scl.Rules.inv_rules true
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                            ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p92)) _p94
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p92))
                                      _p96
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                          (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p77))
                                              (Transcendence.Arith.Scl.Pack.atomP _p76)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                false (nat_lit 1000000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                          (Eq.refl true))
                                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                          (Params.lower p).1))))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                      (Transcendence.Arith.Scl.Pack.atomM _p95))
                                    (Transcendence.Arith.Scl.Pack.atomP _p93)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                      (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false
                                        (nat_lit 10) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                      (↑(Params.B p) : ℝ)).1
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p98))
                                      (Transcendence.Arith.Scl.Pack.atomM _p100) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(Params.m p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p98))
                                            (Transcendence.Arith.Scl.Pack.atomP _p99)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                        (500 : ℕ) (Eq.refl true)).2.1
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                      (↑(Params.q p) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroP
                                                          (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                        (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                            (Transcendence.Arith.Scl.Pack.ofLT
                                                              Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                                (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                              Transcendence.Arith.Scl.Rules.one_rule))
                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                              (1 : ℝ))
                                                            (↑(1000000 : ℕ) : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                              (nat_lit 1000000)
                                                              (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                                              (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                              (nat_lit 0)
                                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                        (Eq.refl true))
                                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                        (Params.lower p).1))
                                                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                      (Params.lower p).2.1)))
                                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                  ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                  (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                              (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                                (Params.lower p).2.2.1))))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                            (Transcendence.Arith.Scl.Pack.atomM _p99))
                                          (Transcendence.Arith.Scl.Pack.atomP _p100)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false (nat_lit 4)
                                            (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ)
                                              false (nat_lit 4) (nat_lit 1)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                      (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p75))
                                        (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p75))
                                              (Transcendence.Arith.Scl.Pack.atomP _p77)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p77))
                                            (Transcendence.Arith.Scl.Pack.atomP _p76)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                              false (nat_lit 1000000) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                        (Params.lower p).1))
                                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                      (Params.lower p).2.1)))
                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                  ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                  (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
                          (Transcendence.Arith.Scl.RealTerm.eqGe
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                            (Transcendence.Arith.Scl.Rules.Scale.linear
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                              (nat_lit 1) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                                (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.Rules.L true
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (4 : ℝ)⁻¹))
                        (Transcendence.Arith.Scl.Rules.L true s) (Transcendence.Arith.Scl.Pack.atomM _p59)
                        (Transcendence.Arith.Scl.Pack.atomP _p49)
                        (Transcendence.Arith.Scl.liftLe true
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                            (4 : ℝ)⁻¹)
                          s hs
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                              (4 : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86)) _p88
                            (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86)) _p90
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((Transcendence.Arith.Scl.Rules.inv_rules true
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p92))
                                        _p94 (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(Params.q p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p92))
                                              _p96
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                        Transcendence.Arith.Scl.Rules.one_rule))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                      (↑(1000000 : ℕ) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                        (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                  (Eq.refl true))
                                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                  (Params.lower p).1))))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (↑(Params.q p) : ℝ))
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                              (Transcendence.Arith.Scl.Pack.atomM _p95))
                                            (Transcendence.Arith.Scl.Pack.atomP _p93)
                                            (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (↑(Params.q p) : ℝ) false (nat_lit 10) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                false (nat_lit 10) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                              (↑(Params.B p) : ℝ)).1
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p98))
                                              (Transcendence.Arith.Scl.Pack.atomM _p100) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p98))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p99)
                                                    (Transcendence.Arith.Scl.chainSW
                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                      (Transcendence.Arith.Scl.chainSW
                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                        (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ)
                                                                (500 : ℕ) (Eq.refl true)).2.1
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                            (↑(Params.B p) : ℝ)
                                                            (Transcendence.Arith.Scl.chainSW
                                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                              (↑(Params.q p) : ℝ)
                                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                (↑(1000000 : ℕ) : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                                (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                                        (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                                      (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 1000000) (1 : ℝ))
                                                                    (↑(1000000 : ℕ) : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                      (nat_lit 1000000)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                      (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                      (nat_lit 1000000) (nat_lit 0)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                        (1000000 : ℕ)))))
                                                                (Eq.refl true))
                                                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                                (Params.q p) (Params.lower p).1))
                                                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p)
                                                              (Params.B p) (Params.lower p).2.1)))
                                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p)
                                                            (500 : ℕ))))
                                                      (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                        (Params.m p) (Params.lower p).2.2.1))))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                    (↑(Params.m p) : ℝ))
                                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p99))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p100)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                                    ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                    (nat_lit 4) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                      (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                              (Eq.refl true))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                              (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                              (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                    (↑(1000000 : ℕ) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                      (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                (Eq.refl true))
                                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                (Params.lower p).1))
                                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                              (Params.lower p).2.1)))
                                        (Transcendence.Arith.Scl.RealTerm.eqGe
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                          ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                          (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p)
                                            (Params.B p))))))
                                  (Transcendence.Arith.Scl.RealTerm.eqGe
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      false (nat_lit 1) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                ((1 : ℝ) *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                    (4 : ℝ)⁻¹))
                                (Transcendence.Arith.Scl.Pack.atomM _p89)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                  (Transcendence.Arith.Scl.Pack.atomP _p87))
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                    (4 : ℝ)⁻¹)
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                  false (nat_lit 1) (nat_lit 3)
                                  (Transcendence.Arith.Scl.Rules.Scale.right
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                    (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                                    (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                            (Eq.refl true)))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 65535)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true s))
                        (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * s))
                        (Transcendence.Arith.Scl.Pack.addM
                          (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ)))
                          (Transcendence.Arith.Scl.Rules.L true s) (Transcendence.Arith.Scl.Pack.atomM _p50)
                          (Transcendence.Arith.Scl.Pack.atomM _p49))
                        (Transcendence.Arith.Scl.Pack.atomP _p52)
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                                                  s).2.2.2.2.2.2.2.2.2.2.1
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                                s).1
                            ((Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (40 : ℕ)
                                    (Eq.refl true)).2.1
                              ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                    ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                            (Eq.refl true)).2.1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p75))
                                            (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.lower p).1))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                          (Params.lower p).2.1)))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                      (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                  (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                    (Params.lower p).2.2.1))
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p81))
                                    (Transcendence.Arith.Scl.Pack.atomM _p82) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p81))
                                          (Transcendence.Arith.Scl.Pack.atomP _p83)
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p75))
                                              (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                  (Transcendence.Arith.Scl.Pack.ofLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                    Transcendence.Arith.Scl.Rules.one_rule))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                  (↑(1000000 : ℕ) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                    (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                              (Eq.refl true))
                                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                              (Params.lower p).1))))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                        ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p83))
                                        (Transcendence.Arith.Scl.Pack.atomP _p82)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                          (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                            (nat_lit 1000) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                    (Eq.refl true))
                                  (Params.lower p).2.2.2)))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                (4 : ℝ)⁻¹)
                              s
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                  (4 : ℝ)⁻¹)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86)) _p88
                                (nat_lit 3)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86)) _p90
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((Transcendence.Arith.Scl.Rules.inv_rules true
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).1
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p92))
                                            _p94 (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(Params.q p) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p92))
                                                  _p96
                                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                          (Transcendence.Arith.Scl.Pack.ofLT
                                                            Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                            Transcendence.Arith.Scl.Rules.one_rule))
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                            (1 : ℝ))
                                                          (↑(1000000 : ℕ) : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                            (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                            (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                                                            (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                      (Eq.refl true))
                                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                      (Params.lower p).1))))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                                  (↑(Params.q p) : ℝ))
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 10)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p95))
                                                (Transcendence.Arith.Scl.Pack.atomP _p93)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false
                                                  (nat_lit 10) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ)
                                                    false (nat_lit 10) (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                            ((Transcendence.Arith.Scl.Rules.mul_rules true (↑((4 : ℕ) * Params.m p) : ℝ)
                                                  (↑(Params.B p) : ℝ)).1
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑((4 : ℕ) * Params.m p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.concludeLT
                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                  (Transcendence.Arith.Scl.Pack.zeroP
                                                    (Transcendence.Arith.Scl.Pack.envOf _p98))
                                                  (Transcendence.Arith.Scl.Pack.atomM _p100) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Pack.sum
                                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                                                      (Transcendence.Arith.Scl.Pack.ofLT
                                                        Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.zeroM
                                                          (Transcendence.Arith.Scl.Pack.envOf _p98))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p99)
                                                        (Transcendence.Arith.Scl.chainSW
                                                          Transcendence.Arith.Scl.RealTerm.zero
                                                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                                          (Transcendence.Arith.Scl.chainSW
                                                            Transcendence.Arith.Scl.RealTerm.zero
                                                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                            (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                            ((Transcendence.Arith.Scl.Rules.npowLit true
                                                                    (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                                                              (Transcendence.Arith.Scl.chainSW
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                                (Transcendence.Arith.Scl.chainSW
                                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                                    (↑(1000000 : ℕ) : ℝ)
                                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                                      (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                                    (Transcendence.Arith.Scl.Pack.atomM _p76)
                                                                    (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Pack.sum
                                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                                            (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                        (Transcendence.Arith.Scl.RealTerm.scale
                                                                          (nat_lit 1000000) (1 : ℝ))
                                                                        (↑(1000000 : ℕ) : ℝ)
                                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ)
                                                                          (nat_lit 1000000)
                                                                          (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                                        (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                          (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                                                          (nat_lit 1000000) (nat_lit 0)
                                                                          (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                            (1000000 : ℕ)))))
                                                                    (Eq.refl true))
                                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ)
                                                                    (Params.q p) (Params.lower p).1))
                                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p)
                                                                  (Params.B p) (Params.lower p).2.1)))
                                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                                              (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p)
                                                                (500 : ℕ))))
                                                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ))
                                                            (Params.m p) (Params.lower p).2.2.1))))
                                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                                        (↑(Params.m p) : ℝ))
                                                      ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ)
                                                        (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p99))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p100)
                                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) (↑(Params.m p) : ℝ) false
                                                        (nat_lit 4) (nat_lit 0)
                                                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ)
                                                          (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                                                  (Eq.refl true))
                                                (Transcendence.Arith.Scl.RealTerm.eqGe (↑((4 : ℕ) * Params.m p) : ℝ)
                                                  ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                                  (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))
                                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p76) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p75))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000)
                                                          (1 : ℝ))
                                                        (↑(1000000 : ℕ) : ℝ)
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p77))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p76)
                                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ)
                                                          (1 : ℝ) false (nat_lit 1000000) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                                    (Eq.refl true))
                                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                    (Params.lower p).1))
                                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                                  (Params.lower p).2.1)))
                                            (Transcendence.Arith.Scl.RealTerm.eqGe
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                                              ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                                              (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p)
                                                (Params.B p))))))
                                      (Transcendence.Arith.Scl.RealTerm.eqGe
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                        (Transcendence.Arith.Scl.Rules.Scale.linear
                                          ((1 : ℝ) *
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                          false (nat_lit 1) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                            false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                        (4 : ℝ)⁻¹))
                                    (Transcendence.Arith.Scl.Pack.atomM _p89)
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4)
                                      (Transcendence.Arith.Scl.Pack.atomP _p87))
                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) *
                                        (4 : ℝ)⁻¹)
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                      false (nat_lit 1) (nat_lit 3)
                                      (Transcendence.Arith.Scl.Rules.Scale.right
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                                        (4 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 4)
                                        (Transcendence.Arith.Scl.Rules.Scale.inv (4 : ℝ) false (nat_lit 4) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))))
                                (Eq.refl true))
                              hs)))))))))))
        (Eq.refl true)))
)

theorem inv_freq_le {u : ℝ} (hu : 0 < u) (i : Fin p.B) :
    (freq p u i)⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u := by
  exact (
Classical.byContradiction
  fun
    (h :
      ¬((16 : ℝ) ^ (↑i : ℕ) / u *
                ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
              (8 : ℝ))⁻¹ ≤
          (↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 82128));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ))) _p7;
  let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true u) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((16 : ℝ) ^ (↑i : ℕ) / u *
              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
            (8 : ℝ))⁻¹)
      _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((16 : ℝ) ^ (↑i : ℕ) / u *
            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
          (8 : ℝ)⁻¹))
      _p10;
  let _p12 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p12;
  let _p14 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (3 : ℕ))) _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((16 : ℝ) ^ (↑i : ℕ) / u *
          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
      _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8)) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)) _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
      _p19;
  let _p21 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1)) _p20;
  let _p22 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p21;
  let _p23 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) ^ (↑i : ℕ))) _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true u⁻¹) _p24;
  let _p26 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
      _p25;
  let _p27 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p26;
  let _p28 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (16 : ℝ)) _p27;
  let _p29 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(↑i : ℕ) : ℝ) _p28;
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
      _p29;
  let _p31 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
      _p30;
  let _p32 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) _p31;
  let _p33 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p32;
  let _p34 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) _p33;
  let _p35 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))) _p34;
  let _p36 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p35;
  let _p37 := Transcendence.Arith.Scl.Pack.full _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
  let _p42 := Transcendence.Arith.Scl.Pack.tail _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.tail _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 68));
  let _p45 := Transcendence.Arith.Scl.Pack.Slots.cons (16 : ℝ) _p44;
  let _p46 := Transcendence.Arith.Scl.Pack.full _p45;
  let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
  let _p48 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((16 : ℝ) ^ (↑i : ℕ) / u *
          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
        (8 : ℝ)⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 36));
  let _p49 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((16 : ℝ) ^ (↑i : ℕ) / u *
        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
      _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.full _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p50;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p43;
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
  let _p75 := Transcendence.Arith.Scl.Pack.tail _p74;
  let _p76 := Transcendence.Arith.Scl.Pack.tail _p75;
  let _p77 := Transcendence.Arith.Scl.Pack.tail _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.tail _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.tail _p78;
  let _p80 := Transcendence.Arith.Scl.Pack.tail _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.tail _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.atomP _p54;
  let _p83 := Transcendence.Arith.Scl.Pack.atomP _p37;
  let _p84 := Transcendence.Arith.Scl.Pack.atomP _p40;
  let _p85 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p86 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.full _p86;
  let _p88 := Transcendence.Arith.Scl.Pack.tail _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.atomP _p69;
  let _p90 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p91 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.full _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.tail _p92;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p43)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p42)
                    (Transcendence.Arith.Scl.Pack.atomP _p41))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true ((10 : ℝ) * (↑(Params.q p) : ℝ))
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.RealTerm.notLe
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                      Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.revLe
                        (Transcendence.Arith.Scl.RealTerm.le
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                          Transcendence.Arith.Scl.RealTerm.zero)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                        Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.inv_rules true
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.2.2.2
                        (Transcendence.Arith.Scl.RealTerm.notLe
                          ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                          Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.revLe
                            (Transcendence.Arith.Scl.RealTerm.le
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                              Transcendence.Arith.Scl.RealTerm.zero)
                            ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                              ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            Transcendence.Arith.Scl.RealTerm.zero
                            ((Transcendence.Arith.Scl.Rules.mul_rules true ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹).2.2.2.2.2.1
                              (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                                ((Transcendence.Arith.Scl.Rules.mul_rules true ((16 : ℝ) ^ (↑i : ℕ)) u⁻¹).1
                                  ((Transcendence.Arith.Scl.Rules.pow_rules true (16 : ℝ) (↑i : ℕ)).2.1
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (16 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p45))
                                      (Transcendence.Arith.Scl.Pack.atomM _p46) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p45))
                                            (Transcendence.Arith.Scl.Pack.atomP _p47)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (1 : ℝ)) (16 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 16)
                                            (Transcendence.Arith.Scl.Pack.atomM _p47))
                                          (Transcendence.Arith.Scl.Pack.atomP _p46)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (16 : ℝ) (1 : ℝ) false
                                            (nat_lit 16) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))
                                      (Eq.refl true)))
                                  ((Transcendence.Arith.Scl.Rules.inv_rules true u).2.1 hu))))
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                              ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p49))
                                (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                        (8 : ℝ)⁻¹)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p49))
                                      (Transcendence.Arith.Scl.Pack.atomP _p51)
                                      (Transcendence.Arith.Scl.RealTerm.notLe
                                        ((16 : ℝ) ^ (↑i : ℕ) / u *
                                            ((1 : ℝ) /
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                          (8 : ℝ)⁻¹)
                                        Transcendence.Arith.Scl.RealTerm.zero
                                        (Transcendence.Arith.Scl.revLe
                                          (Transcendence.Arith.Scl.RealTerm.le
                                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                                                ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                              (8 : ℝ)⁻¹)
                                            Transcendence.Arith.Scl.RealTerm.zero)
                                          ((16 : ℝ) ^ (↑i : ℕ) / u *
                                                ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                              (8 : ℝ))⁻¹
                                          Transcendence.Arith.Scl.RealTerm.zero
                                          (Transcendence.Arith.Scl.Rules.inv_rules true
                                                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                                                        ((1 : ℝ) /
                                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                                      (8 : ℝ))).2.2.2.2
                                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                            ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u)
                                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                                                  ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                                (8 : ℝ))⁻¹
                                            ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                          ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ))
                                                          u).2.2.2.2.1
                                              ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                                                            ((↑(Params.B p) : ℝ) ^ (3 : ℕ))).2.2.2.2.1
                                                (Transcendence.Arith.Scl.Rules.nat_rules (Params.m p)).1
                                                ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (3 : ℕ)
                                                      (Eq.refl true)).1
                                                  (Transcendence.Arith.Scl.Rules.nat_rules (Params.B p)).1))
                                              (Transcendence.Arith.Scl.RealTerm.weaken
                                                Transcendence.Arith.Scl.RealTerm.zero u hu))
                                            (Transcendence.Arith.Scl.Asym.realNLe
                                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                                    ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                                  (8 : ℝ))⁻¹
                                              ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u) h))))))
                                  (Transcendence.Arith.Scl.Pack.ofEq
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                        (8 : ℝ)⁻¹))
                                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                    (Transcendence.Arith.Scl.Pack.scaleM
                                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                        (8 : ℝ)⁻¹)
                                      (nat_lit 8) (Transcendence.Arith.Scl.Pack.atomM _p51))
                                    (Transcendence.Arith.Scl.Pack.atomP _p50)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                        (8 : ℝ)⁻¹)
                                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                      false (nat_lit 1) (nat_lit 7)
                                      (Transcendence.Arith.Scl.Rules.Scale.right
                                        ((16 : ℝ) ^ (↑i : ℕ) / u *
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                        (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                                        (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.RealTerm.eqLe
                                ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                (Transcendence.Arith.Scl.Monomial.Proof.dist ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                  ((16 : ℝ) ^ (↑i : ℕ) / u *
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                  ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  (Transcendence.Arith.Scl.Monomial.Proof.join
                                    ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                    ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                      ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))))
                                    (Transcendence.Arith.Scl.Monomial.Proof.merge ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                      ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                        (1 : ℝ))
                                      ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                        ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.merge ((16 : ℝ) ^ (↑i : ℕ)) u⁻¹
                                        ((16 : ℝ) ^ (↑i : ℕ) * (1 : ℝ)) (u⁻¹ * (1 : ℝ))
                                        ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single ((16 : ℝ) ^ (↑i : ℕ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single u⁻¹)
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeL ((16 : ℝ) ^ (↑i : ℕ)) (1 : ℝ)
                                          (u⁻¹ * (1 : ℝ)) (u⁻¹ * (1 : ℝ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.left (u⁻¹ * (1 : ℝ)))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                                      (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                        ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))) (1 : ℝ)
                                        ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.right
                                          ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))))))
                                    (Transcendence.Arith.Scl.Monomial.Proof.merge ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹)
                                      ((1 : ℝ) *
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                      ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                      ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                        (1 : ℝ))
                                      ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ *
                                        ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.merge ((16 : ℝ) ^ (↑i : ℕ)) u⁻¹
                                        ((16 : ℝ) ^ (↑i : ℕ) * (1 : ℝ)) (u⁻¹ * (1 : ℝ))
                                        ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single ((16 : ℝ) ^ (↑i : ℕ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.single u⁻¹)
                                        (Transcendence.Arith.Scl.Monomial.Proof.takeL ((16 : ℝ) ^ (↑i : ℕ)) (1 : ℝ)
                                          (u⁻¹ * (1 : ℝ)) (u⁻¹ * (1 : ℝ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.left (u⁻¹ * (1 : ℝ)))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.single
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                                      (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                        ((1 : ℝ) *
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                        ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ))) (1 : ℝ)
                                        ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.right
                                          ((16 : ℝ) ^ (↑i : ℕ) * (u⁻¹ * (1 : ℝ)))))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹ *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                                  (Transcendence.Arith.Scl.Rules.Scale.linear
                                    ((1 : ℝ) *
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                    false (nat_lit 1) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                                      false (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 2969)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                  (Transcendence.Arith.Scl.Pack.atomP _p81) Transcendence.Arith.Scl.Rules.one_rule)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 2969)
                (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p81) (Transcendence.Arith.Scl.Pack.atomP _p79)
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true
                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                        (8 : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.L true
                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                        (8 : ℝ)⁻¹)))
                  (Transcendence.Arith.Scl.Pack.atomM _p71) (Transcendence.Arith.Scl.Pack.atomM _p70)
                  (Transcendence.Arith.Scl.Rules.inv_rules true
                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                        (8 : ℝ))).1))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (3 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomM _p69))
                  (Transcendence.Arith.Scl.Pack.atomP _p65)
                  (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (3 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8))
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.atomP _p60))
                  (Transcendence.Arith.Scl.Pack.atomP _p63)
                  (Transcendence.Arith.Scl.Rules.Scale.Kinv true (nat_lit 8)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p55) (Transcendence.Arith.Scl.Pack.atomP _p61)
                  (Transcendence.Arith.Scl.Rules.compareEq true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                    (Transcendence.Arith.Scl.Rules.Scale.linear
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false (nat_lit 1)
                      (nat_lit 0)
                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                        (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 8) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p60) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p82)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 8) (nat_lit 3) (nat_lit 2)
                    (Eq.refl true)))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (16 : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) ^ (↑i : ℕ))) (Transcendence.Arith.Scl.Pack.atomM _p53)
                  (Transcendence.Arith.Scl.Pack.atomP _p57)
                  (Transcendence.Arith.Scl.Rules.pow_rules true (16 : ℝ) (↑i : ℕ)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg (Transcendence.Arith.Scl.Rules.L true u))
                  (Transcendence.Arith.Scl.Rules.L true u⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM (Transcendence.Arith.Scl.Rules.L true u)
                    (Transcendence.Arith.Scl.Pack.atomP _p72))
                  (Transcendence.Arith.Scl.Pack.atomP _p56) (Transcendence.Arith.Scl.Rules.inv_rules true u).1)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p43))
                  (Transcendence.Arith.Scl.Pack.atomP _p55)
                  (Transcendence.Arith.Scl.Rules.inv_rules true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1023)
                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (↑(↑i : ℕ) : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p36))
                  (Transcendence.Arith.Scl.Pack.atomP _p52) (Transcendence.Arith.Scl.Rules.nat_rules (↑i : ℕ)).1))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.atomP _p38)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p39)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p82) _p83)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true) (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 4)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    (Transcendence.Arith.Scl.Pack.atomM _p79))
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p83)
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1))
                    ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (16 : ℝ))
                    (Transcendence.Arith.Scl.Pack.atomM _p80) (Transcendence.Arith.Scl.Pack.atomP _p53)
                    (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(↑i : ℕ) : ℝ)
                      (Transcendence.Arith.Scl.Rules.L true (16 : ℝ))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1))
                      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (16 : ℝ))
                      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1))
                      (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                        ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (16 : ℝ)))
                      (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                        ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (16 : ℝ) false (nat_lit 16) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L true
                      ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                    (Transcendence.Arith.Scl.Pack.atomM _p38) (Transcendence.Arith.Scl.Pack.atomP _p76)
                    (Transcendence.Arith.Scl.Rules.compareEq true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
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
                              (Transcendence.Arith.Scl.Monomial.Proof.left ((↑((4 : ℕ) * Params.m p) : ℝ) * (1 : ℝ)))))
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
                        (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p)))))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 4)
                    (Transcendence.Arith.Scl.Pack.atomM _p78))
                  (Transcendence.Arith.Scl.Pack.atomP _p80)
                  (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(↑i : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 16) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Monomial.Proof.scale (↑(↑i : ℕ) : ℝ) (nat_lit 4)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                      (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                        ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))))
                    (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 16) (nat_lit 4) (nat_lit 2)
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1023)
                (Transcendence.Arith.Scl.Pack.ofEqRev ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.atomM _p77) (Transcendence.Arith.Scl.Pack.atomP _p78)
                  (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(↑i : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                    ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                    ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                    (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1023)
                (Transcendence.Arith.Scl.Pack.ofEqRev (↑(↑i : ℕ) : ℝ)
                  ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p52) (Transcendence.Arith.Scl.Pack.atomP _p77)
                  (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(↑i : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (↑(↑i : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                      ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                    (Transcendence.Arith.Scl.Monomial.Proof.join ((↑(↑i : ℕ) : ℝ) * (1 : ℝ)) (↑(↑i : ℕ) : ℝ)
                      ((↑(↑i : ℕ) : ℝ) * (1 : ℝ))
                      (Transcendence.Arith.Scl.Monomial.Proof.merge (↑(↑i : ℕ) : ℝ) (1 : ℝ) ((↑(↑i : ℕ) : ℝ) * (1 : ℝ))
                        (1 : ℝ) ((↑(↑i : ℕ) : ℝ) * (1 : ℝ))
                        (Transcendence.Arith.Scl.Monomial.Proof.single (↑(↑i : ℕ) : ℝ))
                        (Transcendence.Arith.Scl.Monomial.Proof.rfl' (1 : ℝ))
                        (Transcendence.Arith.Scl.Monomial.Proof.right ((↑(↑i : ℕ) : ℝ) * (1 : ℝ))))
                      (Transcendence.Arith.Scl.Monomial.Proof.single (↑(↑i : ℕ) : ℝ)))
                    (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                      false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p68) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p82)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2)
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p59)
                  (Transcendence.Arith.Scl.Pack.atomP _p66)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6)
                      (Transcendence.Arith.Scl.Pack.atomM _p54))
                    (Transcendence.Arith.Scl.Pack.atomM _p58))
                  (Transcendence.Arith.Scl.Pack.atomP _p59)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                    (nat_lit 15625) (Eq.refl true) (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6)
                    (Transcendence.Arith.Scl.Pack.atomM _p37))
                  (Transcendence.Arith.Scl.Pack.atomP _p58)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p66)
                    _p84
                    (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                        (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                              (Transcendence.Arith.Scl.Pack.atomP _p88) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p88))
                            (Transcendence.Arith.Scl.Pack.atomP _p87)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 511)
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p40)
                    _p89
                    (Transcendence.Arith.Scl.liftLe true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                      (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                        (↑(Params.q p) : ℝ)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                          (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                (Transcendence.Arith.Scl.Pack.atomP _p88) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                (Transcendence.Arith.Scl.Pack.atomM _p88))
                              (Transcendence.Arith.Scl.Pack.atomP _p87)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p42)
                  (Transcendence.Arith.Scl.Pack.addP _p84 (Transcendence.Arith.Scl.Pack.atomP _p39))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                        false (nat_lit 10) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 10)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                        (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                              (Transcendence.Arith.Scl.Pack.atomP _p88) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p88))
                            (Transcendence.Arith.Scl.Pack.atomP _p87)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) ^ (↑i : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true u⁻¹))
                  (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) ^ (↑i : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true u⁻¹) (Transcendence.Arith.Scl.Pack.atomM _p57)
                    (Transcendence.Arith.Scl.Pack.atomM _p56))
                  (Transcendence.Arith.Scl.Pack.atomP _p62)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true ((16 : ℝ) ^ (↑i : ℕ)) u⁻¹).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((16 : ℝ) ^ (↑i : ℕ)) u⁻¹).1
                      ((Transcendence.Arith.Scl.Rules.pow_rules true (16 : ℝ) (↑i : ℕ)).2.1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (16 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p45))
                          (Transcendence.Arith.Scl.Pack.atomM _p46) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 15)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p45))
                                (Transcendence.Arith.Scl.Pack.atomP _p47) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (1 : ℝ)) (16 : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 16)
                                (Transcendence.Arith.Scl.Pack.atomM _p47))
                              (Transcendence.Arith.Scl.Pack.atomP _p46)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (16 : ℝ) (1 : ℝ) false (nat_lit 16)
                                (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16)))))
                          (Eq.refl true)))
                      ((Transcendence.Arith.Scl.Rules.inv_rules true u).2.1 hu))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (3 : ℕ))))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (3 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.atomM _p67) (Transcendence.Arith.Scl.Pack.atomM _p65))
                  (Transcendence.Arith.Scl.Pack.atomP _p73)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                                            ((↑(Params.B p) : ℝ) ^ (3 : ℕ))).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                          ((↑(Params.B p) : ℝ) ^ (3 : ℕ))).1
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                          ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                              (↑(Params.B p) : ℝ)
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                                  (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                        (Transcendence.Arith.Scl.Pack.atomP _p88)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p88))
                                      (Transcendence.Arith.Scl.Pack.atomP _p87)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                        (nat_lit 1000000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                  (Eq.refl true))
                                (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                              (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                          (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                            (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                        (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                          (Params.lower p).2.2.1))
                      ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (3 : ℕ) (Eq.refl true)).2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                          (↑(Params.B p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                            (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                              (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                    (Transcendence.Arith.Scl.Pack.atomP _p88) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p88))
                                  (Transcendence.Arith.Scl.Pack.atomP _p87)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p75)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p67)
                    (Transcendence.Arith.Scl.Pack.atomP _p68))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                        (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false (nat_lit 4)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                      (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (↑(Params.B p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                                (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                      (Transcendence.Arith.Scl.Pack.atomP _p88) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p88))
                                    (Transcendence.Arith.Scl.Pack.atomP _p87)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                        (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                      (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                        (Params.lower p).2.2.1)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                        (8 : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.atomM _p74) (Transcendence.Arith.Scl.Pack.atomP _p71)
                  (Transcendence.Arith.Scl.liftLt true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u)
                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                        (8 : ℝ))⁻¹
                    (Transcendence.Arith.Scl.Asym.realNLe
                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                          (8 : ℝ))⁻¹
                      ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u) h)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ))
                          u).1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                            ((↑(Params.B p) : ℝ) ^ (3 : ℕ))).1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                    (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                (↑(Params.B p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                                    (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                          (Transcendence.Arith.Scl.Pack.atomP _p88)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p88))
                                        (Transcendence.Arith.Scl.Pack.atomP _p87)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                            (Params.lower p).2.2.1))
                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (3 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (↑(Params.B p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                                (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                      (Transcendence.Arith.Scl.Pack.atomP _p88) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p88))
                                    (Transcendence.Arith.Scl.Pack.atomP _p87)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))))
                      hu))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true u))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true u) (Transcendence.Arith.Scl.Pack.atomM _p73)
                    (Transcendence.Arith.Scl.Pack.atomM _p72))
                  (Transcendence.Arith.Scl.Pack.atomP _p74)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ))
                                            u).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ))
                          u).1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                            ((↑(Params.B p) : ℝ) ^ (3 : ℕ))).1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                    (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                (↑(Params.B p) : ℝ)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                                    (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                          (Transcendence.Arith.Scl.Pack.atomP _p88)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p88))
                                        (Transcendence.Arith.Scl.Pack.atomP _p87)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                                (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                              ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                              (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                            (Params.lower p).2.2.1))
                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (3 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (↑(Params.B p) : ℝ)
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                                (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                      (Transcendence.Arith.Scl.Pack.atomP _p88) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p88))
                                    (Transcendence.Arith.Scl.Pack.atomP _p87)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))))
                      hu)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true
                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8)))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                      (8 : ℝ)⁻¹))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.Rules.L true
                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1) (nat_lit 8))
                    (Transcendence.Arith.Scl.Pack.atomM _p64) (Transcendence.Arith.Scl.Pack.atomM _p63))
                  (Transcendence.Arith.Scl.Pack.atomP _p70)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true
                        ((16 : ℝ) ^ (↑i : ℕ) / u *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                          (8 : ℝ)⁻¹)
                        ((16 : ℝ) ^ (↑i : ℕ) / u *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                        false (nat_lit 1) (nat_lit 8)
                        (Transcendence.Arith.Scl.Rules.Scale.right
                          ((16 : ℝ) ^ (↑i : ℕ) / u *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                          (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                          (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8))))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p49))
                      (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              (8 : ℝ)⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p49))
                            (Transcendence.Arith.Scl.Pack.atomP _p51)
                            (Transcendence.Arith.Scl.RealTerm.notLe
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                (8 : ℝ)⁻¹)
                              Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.revLe
                                (Transcendence.Arith.Scl.RealTerm.le
                                  ((16 : ℝ) ^ (↑i : ℕ) / u *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    (8 : ℝ)⁻¹)
                                  Transcendence.Arith.Scl.RealTerm.zero)
                                ((16 : ℝ) ^ (↑i : ℕ) / u *
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                    (8 : ℝ))⁻¹
                                Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.inv_rules true
                                          ((16 : ℝ) ^ (↑i : ℕ) / u *
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                            (8 : ℝ))).2.2.2.2
                                (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                  ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u)
                                  ((16 : ℝ) ^ (↑i : ℕ) / u *
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                      (8 : ℝ))⁻¹
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ)) u).2.2.2.2.1
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                                                  ((↑(Params.B p) : ℝ) ^ (3 : ℕ))).2.2.2.2.1
                                      (Transcendence.Arith.Scl.Rules.nat_rules (Params.m p)).1
                                      ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (3 : ℕ)
                                            (Eq.refl true)).1
                                        (Transcendence.Arith.Scl.Rules.nat_rules (Params.B p)).1))
                                    (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero u
                                      hu))
                                  (Transcendence.Arith.Scl.Asym.realNLe
                                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                        (8 : ℝ))⁻¹
                                    ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u) h))))))
                        (Transcendence.Arith.Scl.Pack.ofEq
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              (8 : ℝ)⁻¹))
                          ((16 : ℝ) ^ (↑i : ℕ) / u *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                          (Transcendence.Arith.Scl.Pack.scaleM
                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              (8 : ℝ)⁻¹)
                            (nat_lit 8) (Transcendence.Arith.Scl.Pack.atomM _p51))
                          (Transcendence.Arith.Scl.Pack.atomP _p50)
                          (Transcendence.Arith.Scl.Rules.Scale.linear
                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              (8 : ℝ)⁻¹)
                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                            false (nat_lit 1) (nat_lit 7)
                            (Transcendence.Arith.Scl.Rules.Scale.right
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                              (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                              (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)))
                    (Transcendence.Arith.Scl.Rules.L true
                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))))
                    (Transcendence.Arith.Scl.Pack.addM
                      (Transcendence.Arith.Scl.Rules.L true ((16 : ℝ) ^ (↑i : ℕ) * u⁻¹))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                      (Transcendence.Arith.Scl.Pack.atomM _p62) (Transcendence.Arith.Scl.Pack.atomM _p61))
                    (Transcendence.Arith.Scl.Pack.atomP _p64)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((16 : ℝ) ^ (↑i : ℕ) / u)
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).2.2.2.2.2.2.2.2.2.2.1
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((16 : ℝ) ^ (↑i : ℕ) / u *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p49))
                        (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                (8 : ℝ)⁻¹)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p49))
                              (Transcendence.Arith.Scl.Pack.atomP _p51)
                              (Transcendence.Arith.Scl.RealTerm.notLe
                                ((16 : ℝ) ^ (↑i : ℕ) / u *
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                  (8 : ℝ)⁻¹)
                                Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.revLe
                                  (Transcendence.Arith.Scl.RealTerm.le
                                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                      (8 : ℝ)⁻¹)
                                    Transcendence.Arith.Scl.RealTerm.zero)
                                  ((16 : ℝ) ^ (↑i : ℕ) / u *
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                      (8 : ℝ))⁻¹
                                  Transcendence.Arith.Scl.RealTerm.zero
                                  (Transcendence.Arith.Scl.Rules.inv_rules true
                                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                                                ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                              (8 : ℝ))).2.2.2.2
                                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u)
                                    ((16 : ℝ) ^ (↑i : ℕ) / u *
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                        (8 : ℝ))⁻¹
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                  ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ)) u).2.2.2.2.1
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                                                    ((↑(Params.B p) : ℝ) ^ (3 : ℕ))).2.2.2.2.1
                                        (Transcendence.Arith.Scl.Rules.nat_rules (Params.m p)).1
                                        ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (3 : ℕ)
                                              (Eq.refl true)).1
                                          (Transcendence.Arith.Scl.Rules.nat_rules (Params.B p)).1))
                                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero u
                                        hu))
                                    (Transcendence.Arith.Scl.Asym.realNLe
                                      ((16 : ℝ) ^ (↑i : ℕ) / u *
                                            ((1 : ℝ) /
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) /
                                          (8 : ℝ))⁻¹
                                      ((↑(Params.m p) : ℝ) * (↑(Params.B p) : ℝ) ^ (3 : ℕ) * u) h))))))
                          (Transcendence.Arith.Scl.Pack.ofEq
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                (8 : ℝ)⁻¹))
                            ((16 : ℝ) ^ (↑i : ℕ) / u *
                              ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                            (Transcendence.Arith.Scl.Pack.scaleM
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                (8 : ℝ)⁻¹)
                              (nat_lit 8) (Transcendence.Arith.Scl.Pack.atomM _p51))
                            (Transcendence.Arith.Scl.Pack.atomP _p50)
                            (Transcendence.Arith.Scl.Rules.Scale.linear
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                (8 : ℝ)⁻¹)
                              ((16 : ℝ) ^ (↑i : ℕ) / u *
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                              false (nat_lit 1) (nat_lit 7)
                              (Transcendence.Arith.Scl.Rules.Scale.right
                                ((16 : ℝ) ^ (↑i : ℕ) / u *
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                (8 : ℝ)⁻¹ false (nat_lit 1) (nat_lit 8)
                                (Transcendence.Arith.Scl.Rules.Scale.inv (8 : ℝ) false (nat_lit 8) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))))))
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true
                      ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                    (Transcendence.Arith.Scl.Pack.atomM _p76)
                    (Transcendence.Arith.Scl.Pack.addP _p89 (Transcendence.Arith.Scl.Pack.atomP _p75))
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).2.2.2.2.2.2.2.2.2.2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.B p) : ℝ)
                            ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))).1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                          (↑(Params.B p) : ℝ)
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                            (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                              (↑(1000000 : ℕ) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p86))
                              (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p86))
                                    (Transcendence.Arith.Scl.Pack.atomP _p88) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p88))
                                  (Transcendence.Arith.Scl.Pack.atomP _p87)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p91))
                          (Transcendence.Arith.Scl.Pack.atomM _p92) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(Params.m p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p91))
                                (Transcendence.Arith.Scl.Pack.atomP _p93)
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.B p ^ (500 : ℕ)) : ℝ) (↑(Params.m p) : ℝ)
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                    ((Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ)
                                            (Eq.refl true)).2.1
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p86))
                                            (Transcendence.Arith.Scl.Pack.atomM _p87) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p86))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p88)
                                                  Transcendence.Arith.Scl.Rules.one_rule))
                                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p88))
                                                (Transcendence.Arith.Scl.Pack.atomP _p87)
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                            (Params.lower p).1))
                                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p)
                                          (Params.lower p).2.1)))
                                    (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                                      ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                                      (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ))))
                                  (Transcendence.Arith.Scl.Asym.natLe (Params.B p ^ (500 : ℕ)) (Params.m p)
                                    (Params.lower p).2.2.1))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑(Params.m p) : ℝ))
                              ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.m p) : ℝ) (nat_lit 4)
                                (Transcendence.Arith.Scl.Pack.atomM _p93))
                              (Transcendence.Arith.Scl.Pack.atomP _p92)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                                (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                  (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                          (Eq.refl true))))))))))))
    (Eq.refl true)
)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
