module

import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Geometry
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-!
# Peel profile and fast-step inequality

The profile `h = 10 max(ell, 0)` guarantees end reads and is held on the letter
body. In Peel, if the source and destination times are separated, we need a bound
on `h` at the destination by a multiple of the length of the momentum move.
This follows directly from linear separation in clock coordinates — even for
the tail bins which are timestamped at the endpoints of our time interval.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params} {c : Frame p} (g : Grid c)

/-- If the bin time changes appreciably, then the length of the momentum move
controls positive `ell` at the destination. -/
lemma Grid.control_fast {src dst : g.Bin} {P Q : Plane}
    (hs : P ∈ g.fan.cover src) (hd : P + Q ∈ g.fan.cover dst)
    (h : p.a ≤ g.time dst - g.time src) (he : 0 < c.ell (P + Q)) :
    p.a / 2 * c.ell (P + Q) ≤ p.M ^ 4 * ‖Q‖ := by
  have ha := (rates p).2.2.1
  by_cases hp : 0 < c.ell P
  · let t := g.time src + δ p
    have hSrc : c.lag t P ≤ 0 :=
      sub_nonpos.mpr ((g.stamp hp hs).2.resolve_left
        (by linarith only [h, ha, g.time_bounds dst]))
    have hDst : 0 ≤ c.lag (g.time dst) (P + Q) :=
      sub_nonneg.mpr ((g.stamp he hd).1.resolve_left
        (by linarith only [h, ha, g.time_bounds src]))
    have ht : |t| ≤ 2 := by
      dsimp [t]
      rw [abs_le]
      constructor <;> linarith only [g.time_bounds src, rates p]
    calc
      _ ≤ (g.time dst - t) * c.ell (P + Q) :=
        mul_le_mul_of_nonneg_right (by dsimp [t]; linarith only [h, rates p]) he.le
      _ ≤ c.lag t (P + Q) := by
        rw [c.lag_sep t (g.time dst)]
        linarith only [hDst]
      _ ≤ c.lag t Q := by rw [c.lag_add]; linarith only [hSrc]
      _ ≤ _ := le_of_abs_le (c.abs_lag_le ht _)
  · calc
      _ ≤ c.ell (P + Q) := mul_le_of_le_one_left he.le (by linarith only [rates p])
      _ ≤ c.ell Q := by rw [c.ell_add]; linarith only [hp]
      _ ≤ p.M ^ 3 * ‖Q‖ := le_of_abs_le (c.abs_ell_le Q)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [M_large p]) (by decide)) (norm_nonneg _)

/-- Peel propagation profile. -/
def Frame.h (c : Frame p) (P : Plane) : ℝ := max (10 * c.ell P) 0

variable {u : Plane → ℝ}

private lemma Frame.h_wall (c : Frame p) (P : Plane) :
    c.h P ≤ p.Z * ‖P‖ := by
  have he := le_of_abs_le (c.abs_ell_le P)
  apply max_le
  · calc
      10 * c.ell P ≤ 10 * (p.M ^ 3 * ‖P‖) := by gcongr
      _ ≤ _ := by exact (
Classical.byContradiction
  fun (h : ¬(10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖) ≤ ((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 54734224));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)) _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))) _p11;
  let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ‖P‖) _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
      _p13;
  let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
      _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖)) _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ))) _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p18;
  let _p20 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p19;
  let _p21 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p20;
  let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p21;
  let _p23 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)) _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.full _p23;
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
  let _p37 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p38 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p37;
  let _p39 := Transcendence.Arith.Scl.Pack.full _p38;
  let _p40 := Transcendence.Arith.Scl.Pack.tail _p39;
  let _p41 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p42 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p41;
  let _p43 := Transcendence.Arith.Scl.Pack.full _p42;
  let _p44 := Transcendence.Arith.Scl.Pack.atomM _p43;
  let _p45 := Transcendence.Arith.Scl.Pack.tail _p43;
  let _p46 := Transcendence.Arith.Scl.Pack.atomP _p45;
  let _p47 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p ^ (3 : ℕ) * ‖P‖)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 44));
  let _p48 := Transcendence.Arith.Scl.Pack.Slots.cons ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖)) _p47;
  let _p49 := Transcendence.Arith.Scl.Pack.full _p48;
  let _p50 := Transcendence.Arith.Scl.Pack.tail _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.tail _p36;
  let _p52 := Transcendence.Arith.Scl.Pack.tail _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.tail _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 := Transcendence.Arith.Scl.Pack.tail _p54;
  let _p56 := Transcendence.Arith.Scl.Pack.tail _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.tail _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.tail _p58;
  let _p60 := Transcendence.Arith.Scl.Pack.tail _p59;
  let _p61 := Transcendence.Arith.Scl.Pack.atomP _p27;
  let _p62 := Transcendence.Arith.Scl.Pack.atomM _p54;
  let _p63 := Transcendence.Arith.Scl.Pack.atomP _p54;
  let _p64 := Transcendence.Arith.Scl.Pack.atomP _p51;
  let _p65 := Transcendence.Arith.Scl.Pack.atomM _p56;
  let _p66 := Transcendence.Arith.Scl.Pack.atomM _p51;
  let _p67 := Transcendence.Arith.Scl.Pack.atomM _p25;
  let _p68 := Transcendence.Arith.Scl.Pack.tail _p60;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖))
                (Transcendence.Arith.Scl.Pack.addM
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true ‖P‖) (Transcendence.Arith.Scl.Pack.atomM _p35)
                  (Transcendence.Arith.Scl.Pack.atomM _p34))
                (Transcendence.Arith.Scl.Pack.atomP _p36)
                ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                                          ‖P‖).2.2.2.2.2.2.2.2.2.2.1
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) ‖P‖).1
                    ((Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                            (Eq.refl true)).2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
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
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                                    (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                          (Transcendence.Arith.Scl.Pack.atomP _p40)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p40))
                                        (Transcendence.Arith.Scl.Pack.atomP _p39)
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
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42)) _p44
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42)) _p46
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                                      (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p38))
                                            (Transcendence.Arith.Scl.Pack.atomP _p40)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p40))
                                          (Transcendence.Arith.Scl.Pack.atomP _p39)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.lower p).1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p45))
                                (Transcendence.Arith.Scl.Pack.atomP _p43)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 1000) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                            (Eq.refl true))
                          (Params.lower p).2.2.2)))
                    (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.revLe
                        (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                        (Params.M p ^ (3 : ℕ) * ‖P‖) Transcendence.Arith.Scl.RealTerm.zero
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2.2.2.1
                          ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).1
                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                              ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                              (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42)) _p44
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42))
                                      _p46 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                    ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p45))
                                    (Transcendence.Arith.Scl.Pack.atomP _p43)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                      (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                        (nat_lit 1000) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                (Eq.refl true))
                              (Params.lower p).2.2.2)))
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Params.M p ^ (3 : ℕ) * ‖P‖)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                          (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 9)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                              ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                              (Transcendence.Arith.Scl.Pack.atomP _p49)
                              (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)
                                ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                                ((Transcendence.Arith.Scl.Rules.mul_rules true
                                              (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) ‖P‖).2.2.2.2.1
                                  (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p)
                                      (60 : ℕ) (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                                  (norm_nonneg P))
                                (Transcendence.Arith.Scl.Asym.realNLe ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                                  (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) h)))
                            (Transcendence.Arith.Scl.Pack.ofEq ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (Params.M p ^ (3 : ℕ) * ‖P‖))
                              (Transcendence.Arith.Scl.Pack.atomM _p49)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10)
                                (Transcendence.Arith.Scl.Pack.atomP _p50))
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                                (Params.M p ^ (3 : ℕ) * ‖P‖) false (nat_lit 10) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (Params.M p ^ (3 : ℕ) * ‖P‖) false
                                  (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                          (Eq.refl true))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 4794849)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p23))
                  (Transcendence.Arith.Scl.Pack.atomP _p60) Transcendence.Arith.Scl.Rules.one_rule))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 4794849)
                (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p60) (Transcendence.Arith.Scl.Pack.atomP _p56)
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 479)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.atomP _p24)
                (Transcendence.Arith.Scl.Rules.compareEq true (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                  ((↑(Params.B p) : ℝ) ^ (500 : ℕ)) (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 479)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500)
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (nat_lit 500) (Transcendence.Arith.Scl.Pack.atomM _p32))
                  (Transcendence.Arith.Scl.Pack.atomP _p33)
                  (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)))
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)) (nat_lit 60)
                    (Transcendence.Arith.Scl.Pack.atomM _p31))
                  (Transcendence.Arith.Scl.Pack.atomP _p35)
                  (Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                          (Eq.refl true)).2.2.1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                (Transcendence.Arith.Scl.Pack.atomM _p29) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) _p61)
                (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).2.2.1))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 240455)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p58)
                  (Transcendence.Arith.Scl.Pack.atomP _p26)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 240455)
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
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6) _p62)
                    (Transcendence.Arith.Scl.Pack.atomM _p53))
                  (Transcendence.Arith.Scl.Pack.atomP _p58)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                    (nat_lit 15625) (Eq.refl true) (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 455)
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
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3) _p62)
                  (Transcendence.Arith.Scl.Pack.atomM _p52))
                (Transcendence.Arith.Scl.Pack.atomP _p57)
                (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125)
                  (Eq.refl true) (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p55)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p63) _p64)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1444095)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p65 _p63
                  (Transcendence.Arith.Scl.Rules.Scale.K2 true)))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 240455)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                (Transcendence.Arith.Scl.Pack.scaleM
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6) _p66)
                (Transcendence.Arith.Scl.Pack.atomP _p53)
                (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                  (Eq.refl true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 455)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3) _p66)
                  (Transcendence.Arith.Scl.Pack.atomP _p52)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 5640)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p65)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p64)
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 240455)
              (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p26)
                (Transcendence.Arith.Scl.Pack.atomP _p25)
                (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                    (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                          (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                          (Transcendence.Arith.Scl.Pack.atomM _p40))
                        (Transcendence.Arith.Scl.Pack.atomP _p39)
                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false (nat_lit 1000000)
                          (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 239999)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p67
                  (Transcendence.Arith.Scl.Pack.atomP _p32)
                  (Transcendence.Arith.Scl.liftLe true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                        (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                              (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p40))
                            (Transcendence.Arith.Scl.Pack.atomP _p39)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 455)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p68) _p61
                  (Transcendence.Arith.Scl.liftLe true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                    (Params.lower p).2.2.2
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42)) _p44 (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42)) _p46
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                                (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                      (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p40))
                                    (Transcendence.Arith.Scl.Pack.atomP _p39)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                            (Transcendence.Arith.Scl.Pack.atomM _p45))
                          (Transcendence.Arith.Scl.Pack.atomP _p43)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                              (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                      (Eq.refl true))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 455)
              (Transcendence.Arith.Scl.Pack.ofEqRev
                (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p67
                  (Transcendence.Arith.Scl.Pack.atomM _p57))
                (Transcendence.Arith.Scl.Pack.atomP _p68)
                ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                      false (nat_lit 1000) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 1000)
                        (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                      (Eq.refl true)).1
                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                    (↑(Params.q p) : ℝ)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                      (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                            (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                            (Transcendence.Arith.Scl.Pack.atomM _p40))
                          (Transcendence.Arith.Scl.Pack.atomP _p39)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                            (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                      (Eq.refl true))
                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 479)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p24)
                  (Transcendence.Arith.Scl.Pack.atomP _p28)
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
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                              (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                    (Transcendence.Arith.Scl.Pack.atomP _p40) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p40))
                                  (Transcendence.Arith.Scl.Pack.atomP _p39)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true ‖P‖))
                  (Transcendence.Arith.Scl.Pack.atomM _p30)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p29)
                    (Transcendence.Arith.Scl.Pack.atomP _p34))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      (Params.M p ^ (3 : ℕ) * ‖P‖)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                      (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 9)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                          ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                          (Transcendence.Arith.Scl.Pack.atomP _p49)
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                            (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)
                            ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                            ((Transcendence.Arith.Scl.Rules.mul_rules true
                                          (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) ‖P‖).2.2.2.2.1
                              (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                                  (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                              (norm_nonneg P))
                            (Transcendence.Arith.Scl.Asym.realNLe ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                              (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) h)))
                        (Transcendence.Arith.Scl.Pack.ofEq ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Transcendence.Arith.Scl.Pack.atomM _p49)
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10) (Transcendence.Arith.Scl.Pack.atomP _p50))
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                            (Params.M p ^ (3 : ℕ) * ‖P‖) false (nat_lit 10) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (Params.M p ^ (3 : ℕ) * ‖P‖) false
                              (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                      (Eq.refl true)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
              (Transcendence.Arith.Scl.Pack.ofEq
                (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖)))
                (Transcendence.Arith.Scl.RealTerm.add
                  (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (3 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                (Transcendence.Arith.Scl.Pack.atomM _p59)
                (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p30)
                  (Transcendence.Arith.Scl.Pack.atomP _p55))
                ((Transcendence.Arith.Scl.Rules.Scale.lift true ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                      (Params.M p ^ (3 : ℕ) * ‖P‖) false (nat_lit 10) (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (Params.M p ^ (3 : ℕ) * ‖P‖) false (nat_lit 10)
                        (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                      (Eq.refl true)).1
                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                    (Params.M p ^ (3 : ℕ) * ‖P‖)
                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                    (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 9)
                    (Transcendence.Arith.Scl.Pack.sum
                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                        ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                        (Transcendence.Arith.Scl.Pack.atomP _p49)
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                          (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)
                          ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                                        ‖P‖).2.2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                            (norm_nonneg P))
                          (Transcendence.Arith.Scl.Asym.realNLe ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                            (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) h)))
                      (Transcendence.Arith.Scl.Pack.ofEq ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (Params.M p ^ (3 : ℕ) * ‖P‖))
                        (Transcendence.Arith.Scl.Pack.atomM _p49)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10) (Transcendence.Arith.Scl.Pack.atomP _p50))
                        (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                          (Params.M p ^ (3 : ℕ) * ‖P‖) false (nat_lit 10) (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (Params.M p ^ (3 : ℕ) * ‖P‖) false
                            (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 479)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p28)
                    (Transcendence.Arith.Scl.Pack.atomM _p27))
                  (Transcendence.Arith.Scl.Pack.atomP _p31)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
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
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                                  (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                        (Transcendence.Arith.Scl.Pack.atomP _p40)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p40))
                                      (Transcendence.Arith.Scl.Pack.atomP _p39)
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
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42)) _p44
                          (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(Params.q p) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42)) _p46
                                (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                                    (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p38))
                                          (Transcendence.Arith.Scl.Pack.atomP _p40)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p40))
                                        (Transcendence.Arith.Scl.Pack.atomP _p39)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                          (nat_lit 1000000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                    (Eq.refl true))
                                  (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                              ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                (Transcendence.Arith.Scl.Pack.atomM _p45))
                              (Transcendence.Arith.Scl.Pack.atomP _p43)
                              (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                  (nat_lit 1000) (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                          (Eq.refl true))
                        (Params.lower p).2.2.2)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖))
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖)))
                  (Transcendence.Arith.Scl.Pack.atomM _p36) (Transcendence.Arith.Scl.Pack.atomP _p59)
                  (Transcendence.Arith.Scl.liftLt true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)
                    ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                    (Transcendence.Arith.Scl.Asym.realNLe ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                      (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) h)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                          ‖P‖).1
                      ((Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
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
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                                      (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p38))
                                            (Transcendence.Arith.Scl.Pack.atomP _p40)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p40))
                                          (Transcendence.Arith.Scl.Pack.atomP _p39)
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
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42)) _p44
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42)) _p46
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p38))
                                        (Transcendence.Arith.Scl.Pack.atomM _p39) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p38))
                                              (Transcendence.Arith.Scl.Pack.atomP _p40)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p40))
                                            (Transcendence.Arith.Scl.Pack.atomP _p39)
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
                                    (Transcendence.Arith.Scl.Pack.atomM _p45))
                                  (Transcendence.Arith.Scl.Pack.atomP _p43)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                      (nat_lit 1000) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                              (Eq.refl true))
                            (Params.lower p).2.2.2)))
                      (Transcendence.Arith.Scl.RealTerm.notLe ‖P‖ Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le ‖P‖ Transcendence.Arith.Scl.RealTerm.zero)
                          (Params.M p ^ (3 : ℕ) * ‖P‖) Transcendence.Arith.Scl.RealTerm.zero
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (3 : ℕ)) ‖P‖).2.2.2.2.2.1
                            ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (3 : ℕ) (Eq.refl true)).1
                              (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                  ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42)) _p44
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42))
                                        _p46 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p45))
                                      (Transcendence.Arith.Scl.Pack.atomP _p43)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                        (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                          (nat_lit 1000) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                  (Eq.refl true))
                                (Params.lower p).2.2.2)))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (Params.M p ^ (3 : ℕ) * ‖P‖)
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p48))
                            (Transcendence.Arith.Scl.Pack.atomM _p50) (nat_lit 9)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p48))
                                (Transcendence.Arith.Scl.Pack.atomP _p49)
                                (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                  (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)
                                  ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) ‖P‖).2.2.2.2.1
                                    (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p)
                                        (60 : ℕ) (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                                    (norm_nonneg P))
                                  (Transcendence.Arith.Scl.Asym.realNLe ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                                    (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) h)))
                              (Transcendence.Arith.Scl.Pack.ofEq ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (Params.M p ^ (3 : ℕ) * ‖P‖))
                                (Transcendence.Arith.Scl.Pack.atomM _p49)
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10)
                                  (Transcendence.Arith.Scl.Pack.atomP _p50))
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((10 : ℝ) * (Params.M p ^ (3 : ℕ) * ‖P‖))
                                  (Params.M p ^ (3 : ℕ) * ‖P‖) false (nat_lit 10) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (Params.M p ^ (3 : ℕ) * ‖P‖) false
                                    (nat_lit 10) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))
                            (Eq.refl true)))))))))))))
    (Eq.refl true)
)
  · exact (
Classical.byContradiction fun (h : ¬(0 : ℝ) ≤ ((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) ↦
  let _p0 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4));
  let _p1 := Transcendence.Arith.Scl.Pack.full _p0;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.ofLT (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)
        Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p1)
        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p0))
        (Transcendence.Arith.Scl.Asym.realNLe (0 : ℝ) (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖) h))
      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
        (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ) * ‖P‖)
        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p0))
        (Transcendence.Arith.Scl.Pack.atomP _p1)
        ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) ‖P‖).2.2.2.2.1
          (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
          (norm_nonneg P))))
    (Eq.refl true)
)

/-- If `u` is the support function of the letter body, we can pay for
everything controlled by the length of a move using the free knowledge body
whose support is the max on the right. -/
private lemma Frame.pay (c : Frame p)
    (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P)
    (Q : Plane) :
    (20 / p.a * p.M ^ 4) * ‖Q‖ ≤ max (u Q) (p.V * Q 0) := by
  by_cases h : c.Ix.interior Q
  · apply le_max_of_le_right
    calc
      _ ≤ (20 / p.a * p.M ^ 4) * ((1 + p.M) * Q 0) :=
        mul_le_mul_of_nonneg_left (c.norm_bit h)
          (mul_nonneg (div_nonneg (by norm_num) (rates p).2.2.1.le) (by positivity))
      _ ≤ _ := by
        exact (
Classical.byContradiction
  fun
    (h_1 :
      ¬(20 : ℝ) / ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
              Params.M p ^ (4 : ℕ) *
            (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))) ≤
          ((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ))) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1138184144));
  let _p1 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p0;
  let _p2 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))) _p2;
  let _p4 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p3;
  let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)) _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
      _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
      _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp Q (0 : Fin (2 : ℕ))))
      _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((20 : ℝ) / ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
            Params.M p ^ (4 : ℕ) *
          (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))))
      _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((20 : ℝ) / ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
          Params.M p ^ (4 : ℕ)))
      _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1))
      _p14;
  let _p16 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
      _p15;
  let _p17 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      _p16;
  let _p18 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p17;
  let _p19 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
      _p19;
  let _p21 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((20 : ℝ) * ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
      _p20;
  let _p22 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ))) _p21;
  let _p23 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + Params.M p)) _p22;
  let _p24 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p23;
  let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p24;
  let _p26 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
      _p25;
  let _p27 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 20) (nat_lit 1)) _p26;
  let _p28 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
      _p27;
  let _p29 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p28;
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p29;
  let _p31 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
      _p30;
  let _p32 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
      _p31;
  let _p33 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
      _p32;
  let _p34 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) _p33;
  let _p35 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p34;
  let _p36 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) _p35;
  let _p37 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))) _p36;
  let _p38 := Transcendence.Arith.Scl.Pack.full _p37;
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
  let _p66 := Transcendence.Arith.Scl.Pack.tail _p65;
  let _p67 := Transcendence.Arith.Scl.Pack.tail _p66;
  let _p68 := Transcendence.Arith.Scl.Pack.atomP _p50;
  let _p69 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p70 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p69;
  let _p71 := Transcendence.Arith.Scl.Pack.full _p70;
  let _p72 := Transcendence.Arith.Scl.Pack.atomM _p71;
  let _p73 := Transcendence.Arith.Scl.Pack.tail _p71;
  let _p74 := Transcendence.Arith.Scl.Pack.atomP _p73;
  let _p75 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p76 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p75;
  let _p77 := Transcendence.Arith.Scl.Pack.full _p76;
  let _p78 := Transcendence.Arith.Scl.Pack.tail _p77;
  let _p79 := Transcendence.Arith.Scl.Pack.tail _p67;
  let _p80 := Transcendence.Arith.Scl.Pack.tail _p79;
  let _p81 := Transcendence.Arith.Scl.Pack.tail _p80;
  let _p82 := Transcendence.Arith.Scl.Pack.tail _p81;
  let _p83 := Transcendence.Arith.Scl.Pack.tail _p82;
  let _p84 := Transcendence.Arith.Scl.Pack.tail _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.tail _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.tail _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.atomP _p85;
  let _p88 := Transcendence.Arith.Scl.Pack.atomP _p46;
  let _p89 := Transcendence.Arith.Scl.Pack.atomP _p45;
  let _p90 := Transcendence.Arith.Scl.Pack.atomM _p85;
  let _p91 := Transcendence.Arith.Scl.Pack.atomM _p46;
  let _p92 := Transcendence.Arith.Scl.Pack.atomM _p45;
  let _p93 := Transcendence.Arith.Scl.Pack.atomP _p40;
  let _p94 := Transcendence.Arith.Scl.Pack.atomM _p40;
  let _p95 := Transcendence.Arith.Scl.Pack.atomP _p56;
  let _p96 := Transcendence.Arith.Scl.Pack.atomP _p51;
  let _p97 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + Params.M p) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
  let _p98 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p97;
  let _p99 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p) _p98;
  let _p100 := Transcendence.Arith.Scl.Pack.full _p99;
  let _p101 := Transcendence.Arith.Scl.Pack.tail _p100;
  let _p102 := Transcendence.Arith.Scl.Pack.tail _p101;
  let _p103 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 84));
  let _p104 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((20 : ℝ) * ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹) _p103;
  let _p105 := Transcendence.Arith.Scl.Pack.full _p104;
  let _p106 := Transcendence.Arith.Scl.Pack.tail _p105;
  let _p107 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p108 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) _p107;
  let _p109 := Transcendence.Arith.Scl.Pack.full _p108;
  let _p110 := Transcendence.Arith.Scl.Pack.tail _p109;
  let _p111 :=
    Transcendence.Arith.Scl.Pack.Slots.cons ((1 : ℝ) + Params.M p) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 16));
  let _p112 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) _p111;
  let _p113 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p) _p112;
  let _p114 := Transcendence.Arith.Scl.Pack.full _p113;
  let _p115 := Transcendence.Arith.Scl.Pack.tail _p114;
  let _p116 := Transcendence.Arith.Scl.Pack.tail _p115;
  let _p117 := Transcendence.Arith.Scl.Pack.atomP _p114;
  let _p118 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000000004));
  let _p119 := Transcendence.Arith.Scl.Pack.Slots.cons (Params.M p) _p118;
  let _p120 := Transcendence.Arith.Scl.Pack.full _p119;
  let _p121 := Transcendence.Arith.Scl.Pack.tail _p120;
  let _p122 := Transcendence.Arith.Scl.Pack.atomP _p121;
  let _p123 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004004));
  let _p124 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) _p123;
  let _p125 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p124;
  let _p126 := Transcendence.Arith.Scl.Pack.full _p125;
  let _p127 := Transcendence.Arith.Scl.Pack.tail _p126;
  let _p128 := Transcendence.Arith.Scl.Pack.tail _p127;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 8959)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p67) _p68
                  (Transcendence.Arith.Scl.liftLe true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                    (Params.lower p).2.2.2
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70)) _p72 (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p70)) _p74
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                                      (Transcendence.Arith.Scl.Pack.atomP _p78) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p78))
                                    (Transcendence.Arith.Scl.Pack.atomP _p77)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                            (Transcendence.Arith.Scl.Pack.atomM _p73))
                          (Transcendence.Arith.Scl.Pack.atomP _p71)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                              (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                      (Eq.refl true)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 99704825)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p37))
                  (Transcendence.Arith.Scl.Pack.atomP _p86) Transcendence.Arith.Scl.Rules.one_rule)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 99704825)
                (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p86) _p87
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9983)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p59) (Transcendence.Arith.Scl.Pack.atomP _p80)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 9983)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500)
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (nat_lit 500) (Transcendence.Arith.Scl.Pack.atomM _p56))
                  (Transcendence.Arith.Scl.Pack.atomP _p59)
                  (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40)
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)))
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)) (nat_lit 40)
                    (Transcendence.Arith.Scl.Pack.atomM _p55))
                  (Transcendence.Arith.Scl.Pack.atomP _p66)
                  (Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (40 : ℕ)
                          (Eq.refl true)).2.2.1)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                  (Transcendence.Arith.Scl.Pack.atomM _p53) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p68)
                  (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                    (Transcendence.Arith.Scl.RealTerm.neg
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)))
                    (Transcendence.Arith.Scl.Pack.atomM _p49) (Transcendence.Arith.Scl.Pack.atomM _p47)
                    (Transcendence.Arith.Scl.Rules.inv_rules true
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).1))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 20) (nat_lit 1))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.atomM _p48)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p88) _p89)
                    (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5)
                      (Eq.refl true) (Eq.refl true))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p44) (Transcendence.Arith.Scl.Pack.atomP _p47)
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
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 30028287)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p90 _p88
                  (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 117300)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p90)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p89)
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))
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
                    (Transcendence.Arith.Scl.Pack.atomP _p44)
                    (Transcendence.Arith.Scl.Rules.inv_rules true
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).1))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.atomP _p38)
                    (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                      ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p39)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p88) _p89)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p38) (Transcendence.Arith.Scl.Pack.atomP _p84)
                  (Transcendence.Arith.Scl.Rules.compareEq true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                    ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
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
                      (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                        ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                      (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p)))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p82) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p88)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 5000447)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                    (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                    (Transcendence.Arith.Scl.Pack.atomM _p62) (Transcendence.Arith.Scl.Pack.atomP _p81)
                    (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                      (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 5000447)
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
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6) _p91)
                      (Transcendence.Arith.Scl.Pack.atomM _p58))
                    (Transcendence.Arith.Scl.Pack.atomP _p62)
                    (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                      (nat_lit 15625) (Eq.refl true) (Eq.refl true)))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 8959)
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
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3) _p91)
                    (Transcendence.Arith.Scl.Pack.atomM _p57))
                  (Transcendence.Arith.Scl.Pack.atomP _p60)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                    (nat_lit 125) (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 5000447)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6) _p92)
                  (Transcendence.Arith.Scl.Pack.atomP _p58)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                    (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 8959)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3) _p92)
                  (Transcendence.Arith.Scl.Pack.atomP _p57)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 5000447)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p81)
                  _p93
                  (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                      (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                            (Transcendence.Arith.Scl.Pack.atomP _p78) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                            (Transcendence.Arith.Scl.Pack.atomM _p78))
                          (Transcendence.Arith.Scl.Pack.atomP _p77)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                            (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                      (Eq.refl true)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 4991743)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p94 _p95
                  (Transcendence.Arith.Scl.liftLe true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                        (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                              (Transcendence.Arith.Scl.Pack.atomP _p78) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p78))
                            (Transcendence.Arith.Scl.Pack.atomP _p77)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p42)
                  (Transcendence.Arith.Scl.Pack.addP _p93 (Transcendence.Arith.Scl.Pack.atomP _p39))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                        false (nat_lit 10) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 10)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                        (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                              (Transcendence.Arith.Scl.Pack.atomP _p78) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p78))
                            (Transcendence.Arith.Scl.Pack.atomP _p77)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 8959)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p94
                    (Transcendence.Arith.Scl.Pack.atomM _p60))
                  (Transcendence.Arith.Scl.Pack.atomP _p67)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                        false (nat_lit 1000) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 1000)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                        (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                              (Transcendence.Arith.Scl.Pack.atomP _p78) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p78))
                            (Transcendence.Arith.Scl.Pack.atomP _p77)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true
                      ((20 : ℝ) /
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                          Params.M p ^ (4 : ℕ) *
                        (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true
                        ((20 : ℝ) /
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                          Params.M p ^ (4 : ℕ)))
                      (Transcendence.Arith.Scl.Rules.L true (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))))
                    (Transcendence.Arith.Scl.Pack.atomM _p64)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p63)
                      (Transcendence.Arith.Scl.Pack.atomP _p61))
                    ((Transcendence.Arith.Scl.Rules.mul_rules true
                                              ((20 : ℝ) /
                                                  ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                Params.M p ^ (4 : ℕ))
                                              (((1 : ℝ) + Params.M p) *
                                                WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.2.2.2.2.2.2.1
                      (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                        (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                        ((20 : ℝ) /
                              ((1 : ℝ) /
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                            Params.M p ^ (4 : ℕ) *
                          (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                                      (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.1
                          (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (40 : ℕ)
                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                            (WithLp.ofLp Q (0 : Fin (2 : ℕ))) (And.left h)))
                        (Transcendence.Arith.Scl.Asym.realNLe
                          ((20 : ℝ) /
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              Params.M p ^ (4 : ℕ) *
                            (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                          (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ))) h_1)))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9983)
                  (Transcendence.Arith.Scl.Pack.ofLE
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p80)
                    _p96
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
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                                      (Transcendence.Arith.Scl.Pack.atomP _p78) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p78))
                                    (Transcendence.Arith.Scl.Pack.atomP _p77)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                            (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                        (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                          ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                          (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + Params.M p))
                    (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp Q (0 : Fin (2 : ℕ)))))
                  (Transcendence.Arith.Scl.Pack.atomM _p61)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p52)
                    (Transcendence.Arith.Scl.Pack.atomP _p65))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true ((1 : ℝ) + Params.M p)
                                            (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true ((1 : ℝ) + Params.M p)
                          (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).1
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) + Params.M p)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p99))
                        (Transcendence.Arith.Scl.Pack.atomM _p102) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p99))
                            (Transcendence.Arith.Scl.Pack.atomP _p101) Transcendence.Arith.Scl.Rules.one_rule)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p99))
                              (Transcendence.Arith.Scl.Pack.atomP _p100)
                              (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                  ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70)) _p72
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p70))
                                        _p74 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p73))
                                      (Transcendence.Arith.Scl.Pack.atomP _p71)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                        (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                          (nat_lit 1000) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                  (Eq.refl true))
                                (Params.lower p).2.2.2))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) (Params.M p)) ((1 : ℝ) + Params.M p)
                              (Transcendence.Arith.Scl.Pack.addM (1 : ℝ) (Params.M p)
                                (Transcendence.Arith.Scl.Pack.atomM _p101) (Transcendence.Arith.Scl.Pack.atomM _p100))
                              (Transcendence.Arith.Scl.Pack.atomP _p102)
                              (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) (Params.M p)))))
                        (Eq.refl true))
                      (And.left h)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true
                    ((20 : ℝ) /
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                      Params.M p ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true
                      ((20 : ℝ) *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p63)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p54)
                    (Transcendence.Arith.Scl.Pack.atomP _p53))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true
                                            ((20 : ℝ) /
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                            (Params.M p ^ (4 : ℕ))).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.RealTerm.notLe
                      ((20 : ℝ) /
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                        Params.M p ^ (4 : ℕ))
                      Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.revLe
                        (Transcendence.Arith.Scl.RealTerm.le
                          ((20 : ℝ) /
                              ((1 : ℝ) /
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                            Params.M p ^ (4 : ℕ))
                          Transcendence.Arith.Scl.RealTerm.zero)
                        ((20 : ℝ) /
                              ((1 : ℝ) /
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                            Params.M p ^ (4 : ℕ) *
                          (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                        Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.skipGuard
                          (Transcendence.Arith.Scl.RealTerm.le
                            ((20 : ℝ) /
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              Params.M p ^ (4 : ℕ))
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                            (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                          (Transcendence.Arith.Scl.RealTerm.le
                            ((20 : ℝ) /
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                Params.M p ^ (4 : ℕ) *
                              (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                            Transcendence.Arith.Scl.RealTerm.zero)
                          (Transcendence.Arith.Scl.Rules.mul_rules true
                                          ((20 : ℝ) /
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                            Params.M p ^ (4 : ℕ))
                                          (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.2.2.1
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                            (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                            ((Transcendence.Arith.Scl.Rules.mul_rules true ((1 : ℝ) + Params.M p)
                                  (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((1 : ℝ) + Params.M p)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p99))
                                (Transcendence.Arith.Scl.Pack.atomM _p102) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p99))
                                    (Transcendence.Arith.Scl.Pack.atomP _p101) Transcendence.Arith.Scl.Rules.one_rule)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                      (Params.M p)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p99))
                                      (Transcendence.Arith.Scl.Pack.atomP _p100)
                                      (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                        ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                        (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70))
                                          _p72 (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                                (↑(Params.q p) : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p70))
                                                _p74 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000)
                                                (↑(Params.q p) : ℝ))
                                              ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                              (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p73))
                                              (Transcendence.Arith.Scl.Pack.atomP _p71)
                                              (Transcendence.Arith.Scl.Rules.Scale.linear
                                                ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false
                                                (nat_lit 1000) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ)
                                                  false (nat_lit 1000) (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                          (Eq.refl true))
                                        (Params.lower p).2.2.2))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) (Params.M p)) ((1 : ℝ) + Params.M p)
                                      (Transcendence.Arith.Scl.Pack.addM (1 : ℝ) (Params.M p)
                                        (Transcendence.Arith.Scl.Pack.atomM _p101)
                                        (Transcendence.Arith.Scl.Pack.atomM _p100))
                                      (Transcendence.Arith.Scl.Pack.atomP _p102)
                                      (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) (Params.M p)))))
                                (Eq.refl true))
                              (And.left h))))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                          (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                          ((20 : ℝ) /
                                ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                              Params.M p ^ (4 : ℕ) *
                            (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                          ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                                        (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.1
                            (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (40 : ℕ)
                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1
                            (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                              (WithLp.ofLp Q (0 : Fin (2 : ℕ))) (And.left h)))
                          (Transcendence.Arith.Scl.Asym.realNLe
                            ((20 : ℝ) /
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                Params.M p ^ (4 : ℕ) *
                              (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                            (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                            h_1))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p83)
                  (Transcendence.Arith.Scl.Pack.addP _p96 (Transcendence.Arith.Scl.Pack.atomP _p82))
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
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                                      (Transcendence.Arith.Scl.Pack.atomP _p78) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p78))
                                    (Transcendence.Arith.Scl.Pack.atomP _p77)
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
                        (Params.lower p).2.2.1)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 10239)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
                    (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p51)
                      (Transcendence.Arith.Scl.Pack.atomM _p50))
                    (Transcendence.Arith.Scl.Pack.atomP _p55)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ)
                                              (Params.M p)).2.2.2.2.2.2.2.2.2.2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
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
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                    (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                                          (Transcendence.Arith.Scl.Pack.atomP _p78)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p78))
                                        (Transcendence.Arith.Scl.Pack.atomP _p77)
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
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70)) _p72
                            (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                  (↑(Params.q p) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p70)) _p74
                                  (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                      (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p76))
                                            (Transcendence.Arith.Scl.Pack.atomP _p78)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p78))
                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                            (nat_lit 1000000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                      (Eq.refl true))
                                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                      (Params.lower p).1))))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p73))
                                (Transcendence.Arith.Scl.Pack.atomP _p71)
                                (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                    (nat_lit 1000) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                            (Eq.refl true))
                          (Params.lower p).2.2.2)))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true
                      ((20 : ℝ) *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 20) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.atomM _p54)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p49)
                      (Transcendence.Arith.Scl.Pack.atomP _p48))
                    ((Transcendence.Arith.Scl.Rules.Scale.lift true
                          ((20 : ℝ) *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                          false (nat_lit 20) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.left (20 : ℝ)
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                            false (nat_lit 20) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20)))
                          (Eq.refl true)).1
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p104))
                        (Transcendence.Arith.Scl.Pack.atomM _p106) (nat_lit 19)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                            ((20 : ℝ) *
                              ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p104))
                            (Transcendence.Arith.Scl.Pack.atomP _p105)
                            (Transcendence.Arith.Scl.RealTerm.notLe
                              ((20 : ℝ) *
                                ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                              Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.revLe
                                (Transcendence.Arith.Scl.RealTerm.le
                                  ((20 : ℝ) *
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                  Transcendence.Arith.Scl.RealTerm.zero)
                                ((20 : ℝ) /
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                  Params.M p ^ (4 : ℕ))
                                Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.skipGuard
                                  (Transcendence.Arith.Scl.RealTerm.le
                                    ((20 : ℝ) *
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                    Transcendence.Arith.Scl.RealTerm.zero)
                                  (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                                    (Params.M p ^ (4 : ℕ)))
                                  (Transcendence.Arith.Scl.RealTerm.le
                                    ((20 : ℝ) /
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                      Params.M p ^ (4 : ℕ))
                                    Transcendence.Arith.Scl.RealTerm.zero)
                                  (Transcendence.Arith.Scl.Rules.mul_rules true
                                                  ((20 : ℝ) /
                                                    ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                                  (Params.M p ^ (4 : ℕ))).2.2.2.2.2.2.1
                                  (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                      (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                                (Transcendence.Arith.Scl.RealTerm.notLe
                                  ((20 : ℝ) /
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    Params.M p ^ (4 : ℕ))
                                  Transcendence.Arith.Scl.RealTerm.zero
                                  (Transcendence.Arith.Scl.revLe
                                    (Transcendence.Arith.Scl.RealTerm.le
                                      ((20 : ℝ) /
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                        Params.M p ^ (4 : ℕ))
                                      Transcendence.Arith.Scl.RealTerm.zero)
                                    ((20 : ℝ) /
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                        Params.M p ^ (4 : ℕ) *
                                      (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                    Transcendence.Arith.Scl.RealTerm.zero
                                    (Transcendence.Arith.Scl.skipGuard
                                      (Transcendence.Arith.Scl.RealTerm.le
                                        ((20 : ℝ) /
                                            ((1 : ℝ) /
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                          Params.M p ^ (4 : ℕ))
                                        Transcendence.Arith.Scl.RealTerm.zero)
                                      (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                                        (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                      (Transcendence.Arith.Scl.RealTerm.le
                                        ((20 : ℝ) /
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                            Params.M p ^ (4 : ℕ) *
                                          (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                        Transcendence.Arith.Scl.RealTerm.zero)
                                      (Transcendence.Arith.Scl.Rules.mul_rules true
                                                      ((20 : ℝ) /
                                                          ((1 : ℝ) /
                                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                        Params.M p ^ (4 : ℕ))
                                                      (((1 : ℝ) + Params.M p) *
                                                        WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.2.2.1
                                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                        (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                                        ((Transcendence.Arith.Scl.Rules.mul_rules true ((1 : ℝ) + Params.M p)
                                              (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).1
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            ((1 : ℝ) + Params.M p)
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p99))
                                            (Transcendence.Arith.Scl.Pack.atomM _p102) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p99))
                                                (Transcendence.Arith.Scl.Pack.atomP _p101)
                                                Transcendence.Arith.Scl.Rules.one_rule)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                                  (Params.M p)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p99))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p100)
                                                  (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                                    ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                                    (Transcendence.Arith.Scl.Pack.concludeLE
                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p70))
                                                      _p72 (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                            Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p70))
                                                            _p74
                                                            (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000)
                                                            (↑(Params.q p) : ℝ))
                                                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ)
                                                            (nat_lit 1000) (Transcendence.Arith.Scl.Pack.atomM _p73))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p71)
                                                          (Transcendence.Arith.Scl.Rules.Scale.linear
                                                            ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ) false
                                                            (nat_lit 1000) (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ)
                                                              (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 1)
                                                              (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                (nat_lit 1000))))))
                                                      (Eq.refl true))
                                                    (Params.lower p).2.2.2))
                                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                                  (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) (Params.M p))
                                                  ((1 : ℝ) + Params.M p)
                                                  (Transcendence.Arith.Scl.Pack.addM (1 : ℝ) (Params.M p)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p101)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p100))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p102)
                                                  (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) (Params.M p)))))
                                            (Eq.refl true))
                                          (And.left h))))
                                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                      (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                                      ((20 : ℝ) /
                                            ((1 : ℝ) /
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                          Params.M p ^ (4 : ℕ) *
                                        (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                      ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                    (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                                                    (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.1
                                        (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p)
                                            (40 : ℕ) (Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1
                                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                          (WithLp.ofLp Q (0 : Fin (2 : ℕ))) (And.left h)))
                                      (Transcendence.Arith.Scl.Asym.realNLe
                                        ((20 : ℝ) /
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                            Params.M p ^ (4 : ℕ) *
                                          (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                        (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) *
                                          WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                                        h_1)))))))
                          (Transcendence.Arith.Scl.Pack.ofEq
                            ((20 : ℝ) *
                              ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20)
                              ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                            (Transcendence.Arith.Scl.Pack.atomM _p105)
                            (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 20)
                              (Transcendence.Arith.Scl.Pack.atomP _p106))
                            (Transcendence.Arith.Scl.Rules.Scale.linear
                              ((20 : ℝ) *
                                ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                              ((1 : ℝ) /
                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                              false (nat_lit 20) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (20 : ℝ)
                                ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                false (nat_lit 20) (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))))))
                        (Eq.refl true))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p84)
                  (Transcendence.Arith.Scl.Pack.addP _p95 (Transcendence.Arith.Scl.Pack.atomP _p83))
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
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                            (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p76))
                                  (Transcendence.Arith.Scl.Pack.atomP _p78) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p78))
                                (Transcendence.Arith.Scl.Pack.atomP _p77)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p108))
                        (Transcendence.Arith.Scl.Pack.atomM _p109) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p108))
                              (Transcendence.Arith.Scl.Pack.atomP _p110)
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
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                          (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p76))
                                                (Transcendence.Arith.Scl.Pack.atomP _p78)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p78))
                                              (Transcendence.Arith.Scl.Pack.atomP _p77)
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
                              (Transcendence.Arith.Scl.Pack.atomM _p110))
                            (Transcendence.Arith.Scl.Pack.atomP _p109)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                              (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                        (Eq.refl true))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofLT
                  (Transcendence.Arith.Scl.Rules.L true
                    (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((20 : ℝ) /
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                        Params.M p ^ (4 : ℕ) *
                      (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))))
                  (Transcendence.Arith.Scl.Pack.atomM _p79) (Transcendence.Arith.Scl.Pack.atomP _p64)
                  (Transcendence.Arith.Scl.liftLt true
                    (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                    ((20 : ℝ) /
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                        Params.M p ^ (4 : ℕ) *
                      (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                    (Transcendence.Arith.Scl.Asym.realNLe
                      ((20 : ℝ) /
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                          Params.M p ^ (4 : ℕ) *
                        (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                      (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ))) h_1)
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                          (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).1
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
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                      (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p76))
                                            (Transcendence.Arith.Scl.Pack.atomP _p78)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p78))
                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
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
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70)) _p72
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p70)) _p74
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                        (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p76))
                                              (Transcendence.Arith.Scl.Pack.atomP _p78)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p78))
                                            (Transcendence.Arith.Scl.Pack.atomP _p77)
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
                                    (Transcendence.Arith.Scl.Pack.atomM _p73))
                                  (Transcendence.Arith.Scl.Pack.atomP _p71)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                      (nat_lit 1000) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                              (Eq.refl true))
                            (Params.lower p).2.2.2)))
                      (And.left h))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp Q (0 : Fin (2 : ℕ)))))
                  (Transcendence.Arith.Scl.Rules.L true
                    (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.addM
                    (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true (WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                    (Transcendence.Arith.Scl.Pack.atomM _p66) (Transcendence.Arith.Scl.Pack.atomM _p65))
                  (Transcendence.Arith.Scl.Pack.atomP _p79)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                                            (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                          (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).1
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
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                      (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p76))
                                            (Transcendence.Arith.Scl.Pack.atomP _p78)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p78))
                                          (Transcendence.Arith.Scl.Pack.atomP _p77)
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
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70)) _p72
                              (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    (↑(Params.q p) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p70)) _p74
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(1000000 : ℕ) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p76))
                                        (Transcendence.Arith.Scl.Pack.atomM _p77) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.zeroM
                                                (Transcendence.Arith.Scl.Pack.envOf _p76))
                                              (Transcendence.Arith.Scl.Pack.atomP _p78)
                                              Transcendence.Arith.Scl.Rules.one_rule))
                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(1000000 : ℕ) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p78))
                                            (Transcendence.Arith.Scl.Pack.atomP _p77)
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
                                    (Transcendence.Arith.Scl.Pack.atomM _p73))
                                  (Transcendence.Arith.Scl.Pack.atomP _p71)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                      (nat_lit 1000) (nat_lit 1)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                              (Eq.refl true))
                            (Params.lower p).2.2.2)))
                      (And.left h)))))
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
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.2.2.2
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                            (Transcendence.Arith.Scl.RealTerm.notLe
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.revLe
                                (Transcendence.Arith.Scl.RealTerm.le
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  Transcendence.Arith.Scl.RealTerm.zero)
                                ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.inv_rules true
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).2.2.2.2
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p104))
                                  (Transcendence.Arith.Scl.Pack.atomM _p106) (nat_lit 19)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                      ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p104))
                                      (Transcendence.Arith.Scl.Pack.atomP _p105)
                                      (Transcendence.Arith.Scl.RealTerm.notLe
                                        ((20 : ℝ) *
                                          ((1 : ℝ) /
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                        Transcendence.Arith.Scl.RealTerm.zero
                                        (Transcendence.Arith.Scl.revLe
                                          (Transcendence.Arith.Scl.RealTerm.le
                                            ((20 : ℝ) *
                                              ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                            Transcendence.Arith.Scl.RealTerm.zero)
                                          ((20 : ℝ) /
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                            Params.M p ^ (4 : ℕ))
                                          Transcendence.Arith.Scl.RealTerm.zero
                                          (Transcendence.Arith.Scl.skipGuard
                                            (Transcendence.Arith.Scl.RealTerm.le
                                              ((20 : ℝ) *
                                                ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                              Transcendence.Arith.Scl.RealTerm.zero)
                                            (Transcendence.Arith.Scl.RealTerm.le Transcendence.Arith.Scl.RealTerm.zero
                                              (Params.M p ^ (4 : ℕ)))
                                            (Transcendence.Arith.Scl.RealTerm.le
                                              ((20 : ℝ) /
                                                  ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                Params.M p ^ (4 : ℕ))
                                              Transcendence.Arith.Scl.RealTerm.zero)
                                            (Transcendence.Arith.Scl.Rules.mul_rules true
                                                            ((20 : ℝ) /
                                                              ((1 : ℝ) /
                                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                                            (Params.M p ^ (4 : ℕ))).2.2.2.2.2.2.1
                                            (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                                          (Transcendence.Arith.Scl.RealTerm.notLe
                                            ((20 : ℝ) /
                                                ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                              Params.M p ^ (4 : ℕ))
                                            Transcendence.Arith.Scl.RealTerm.zero
                                            (Transcendence.Arith.Scl.revLe
                                              (Transcendence.Arith.Scl.RealTerm.le
                                                ((20 : ℝ) /
                                                    ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                  Params.M p ^ (4 : ℕ))
                                                Transcendence.Arith.Scl.RealTerm.zero)
                                              ((20 : ℝ) /
                                                    ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                  Params.M p ^ (4 : ℕ) *
                                                (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                              Transcendence.Arith.Scl.RealTerm.zero
                                              (Transcendence.Arith.Scl.skipGuard
                                                (Transcendence.Arith.Scl.RealTerm.le
                                                  ((20 : ℝ) /
                                                      ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                    Params.M p ^ (4 : ℕ))
                                                  Transcendence.Arith.Scl.RealTerm.zero)
                                                (Transcendence.Arith.Scl.RealTerm.le
                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                  (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                                (Transcendence.Arith.Scl.RealTerm.le
                                                  ((20 : ℝ) /
                                                        ((1 : ℝ) /
                                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                      Params.M p ^ (4 : ℕ) *
                                                    (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                                  Transcendence.Arith.Scl.RealTerm.zero)
                                                (Transcendence.Arith.Scl.Rules.mul_rules true
                                                                ((20 : ℝ) /
                                                                    ((1 : ℝ) /
                                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                                  Params.M p ^ (4 : ℕ))
                                                                (((1 : ℝ) + Params.M p) *
                                                                  WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.2.2.1
                                                (Transcendence.Arith.Scl.RealTerm.weaken
                                                  Transcendence.Arith.Scl.RealTerm.zero
                                                  (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                                                  ((Transcendence.Arith.Scl.Rules.mul_rules true ((1 : ℝ) + Params.M p)
                                                        (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).1
                                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                                      Transcendence.Arith.Scl.RealTerm.zero ((1 : ℝ) + Params.M p)
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p99))
                                                      (Transcendence.Arith.Scl.Pack.atomM _p102) (nat_lit 0)
                                                      (Transcendence.Arith.Scl.Pack.sum
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p99))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p101)
                                                          Transcendence.Arith.Scl.Rules.one_rule)
                                                        (Transcendence.Arith.Scl.Pack.sum
                                                          (Transcendence.Arith.Scl.Pack.ofLE
                                                            Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                                                            (Transcendence.Arith.Scl.Pack.zeroM
                                                              (Transcendence.Arith.Scl.Pack.envOf _p99))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p100)
                                                            (Transcendence.Arith.Scl.chainWW
                                                              Transcendence.Arith.Scl.RealTerm.zero
                                                              ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                                              (Transcendence.Arith.Scl.Pack.concludeLE
                                                                Transcendence.Arith.Scl.RealTerm.zero
                                                                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                                  (Transcendence.Arith.Scl.Pack.envOf _p70))
                                                                _p72 (nat_lit 0)
                                                                (Transcendence.Arith.Scl.Pack.sum
                                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                                      (↑(Params.q p) : ℝ)
                                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                                        (Transcendence.Arith.Scl.Pack.envOf _p70))
                                                                      _p74
                                                                      (Transcendence.Arith.Scl.Rules.nat_rules
                                                                          (Params.q p)).1))
                                                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                                                    (Transcendence.Arith.Scl.RealTerm.scale
                                                                      (nat_lit 1000) (↑(Params.q p) : ℝ))
                                                                    ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                                                    (Transcendence.Arith.Scl.Pack.scaleM
                                                                      (↑(Params.q p) : ℝ) (nat_lit 1000)
                                                                      (Transcendence.Arith.Scl.Pack.atomM _p73))
                                                                    (Transcendence.Arith.Scl.Pack.atomP _p71)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.linear
                                                                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                                                      (↑(Params.q p) : ℝ) false (nat_lit 1000)
                                                                      (nat_lit 0)
                                                                      (Transcendence.Arith.Scl.Rules.Scale.left
                                                                        (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                                                        (nat_lit 1000) (nat_lit 1)
                                                                        (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                          (nat_lit 1000))))))
                                                                (Eq.refl true))
                                                              (Params.lower p).2.2.2))
                                                          (Transcendence.Arith.Scl.Pack.ofEqRev
                                                            (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) (Params.M p))
                                                            ((1 : ℝ) + Params.M p)
                                                            (Transcendence.Arith.Scl.Pack.addM (1 : ℝ) (Params.M p)
                                                              (Transcendence.Arith.Scl.Pack.atomM _p101)
                                                              (Transcendence.Arith.Scl.Pack.atomM _p100))
                                                            (Transcendence.Arith.Scl.Pack.atomP _p102)
                                                            (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ)
                                                              (Params.M p)))))
                                                      (Eq.refl true))
                                                    (And.left h))))
                                              (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                                (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) *
                                                  WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                                                ((20 : ℝ) /
                                                      ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                    Params.M p ^ (4 : ℕ) *
                                                  (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                                ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                              (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ))
                                                              (WithLp.ofLp Q (0 : Fin (2 : ℕ)))).2.2.2.2.1
                                                  (Transcendence.Arith.Scl.Rules.powEvenRules
                                                      ((↑(Params.m p) : ℝ) * Params.M p) (40 : ℕ)
                                                      (Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1
                                                  (Transcendence.Arith.Scl.RealTerm.weaken
                                                    Transcendence.Arith.Scl.RealTerm.zero
                                                    (WithLp.ofLp Q (0 : Fin (2 : ℕ))) (And.left h)))
                                                (Transcendence.Arith.Scl.Asym.realNLe
                                                  ((20 : ℝ) /
                                                        ((1 : ℝ) /
                                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                      Params.M p ^ (4 : ℕ) *
                                                    (((1 : ℝ) + Params.M p) * WithLp.ofLp Q (0 : Fin (2 : ℕ))))
                                                  (((↑(Params.m p) : ℝ) * Params.M p) ^ (40 : ℕ) *
                                                    WithLp.ofLp Q (0 : Fin (2 : ℕ)))
                                                  h_1)))))))
                                    (Transcendence.Arith.Scl.Pack.ofEq
                                      ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20)
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                      (Transcendence.Arith.Scl.Pack.atomM _p105)
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 20)
                                        (Transcendence.Arith.Scl.Pack.atomP _p106))
                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                        ((20 : ℝ) *
                                          ((1 : ℝ) /
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                        false (nat_lit 20) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (20 : ℝ)
                                          ((1 : ℝ) /
                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                          false (nat_lit 20) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))))))
                                  (Eq.refl true))))
                            (Transcendence.Arith.Scl.RealTerm.eqLe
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
                                  (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 255)
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true ((1 : ℝ) + Params.M p))
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (Params.M p))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))))
                    (Transcendence.Arith.Scl.Pack.atomM _p52)
                    (Transcendence.Arith.Scl.Pack.addP _p68 (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p87))
                    (Transcendence.Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1)
                      ((1 : ℝ) + Params.M p) (Params.M p)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((1 : ℝ) + Params.M p)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p99))
                        (Transcendence.Arith.Scl.Pack.atomM _p102) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p99))
                            (Transcendence.Arith.Scl.Pack.atomP _p101) Transcendence.Arith.Scl.Rules.one_rule)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (Params.M p)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p99))
                              (Transcendence.Arith.Scl.Pack.atomP _p100)
                              (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                  ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p70)) _p72
                                  (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                      (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Params.q p) : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p70))
                                        _p74 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p73))
                                      (Transcendence.Arith.Scl.Pack.atomP _p71)
                                      (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                        (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                          (nat_lit 1000) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                  (Eq.refl true))
                                (Params.lower p).2.2.2))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) (Params.M p)) ((1 : ℝ) + Params.M p)
                              (Transcendence.Arith.Scl.Pack.addM (1 : ℝ) (Params.M p)
                                (Transcendence.Arith.Scl.Pack.atomM _p101) (Transcendence.Arith.Scl.Pack.atomM _p100))
                              (Transcendence.Arith.Scl.Pack.atomP _p102)
                              (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) (Params.M p)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Pack.concludeLE ((1 : ℝ) + Params.M p)
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (Params.M p))
                        (Transcendence.Arith.Scl.Pack.atomP _p116)
                        (Transcendence.Arith.Scl.Pack.scaleM (Params.M p) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p114))
                        (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.ofEq ((1 : ℝ) + Params.M p)
                            (Transcendence.Arith.Scl.RealTerm.add (1 : ℝ) (Params.M p))
                            (Transcendence.Arith.Scl.Pack.atomM _p116)
                            (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p115) _p117)
                            (Transcendence.Arith.Scl.Rules.add_rule (1 : ℝ) (Params.M p)))
                          (Transcendence.Arith.Scl.Pack.ofLE (1 : ℝ) (Params.M p)
                            (Transcendence.Arith.Scl.Pack.atomM _p115) _p117
                            (Transcendence.Arith.Scl.Pack.concludeLE (1 : ℝ) (Params.M p) _p122
                              (Transcendence.Arith.Scl.Pack.atomM _p120) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) (1 : ℝ)) (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p121))
                                  (Transcendence.Arith.Scl.Pack.atomP _p120)
                                  (Transcendence.Arith.Scl.chainWW
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) (1 : ℝ))
                                    ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                    (Transcendence.Arith.Scl.Pack.concludeLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) (1 : ℝ))
                                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1000000000)
                                        (Transcendence.Arith.Scl.Pack.atomP _p128))
                                      (Transcendence.Arith.Scl.Pack.atomM _p126) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                          (Transcendence.Arith.Scl.Pack.ofLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                            (↑(Params.q p) : ℝ)
                                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                              (Transcendence.Arith.Scl.Pack.atomM _p128))
                                            (Transcendence.Arith.Scl.Pack.atomP _p127)
                                            (Transcendence.Arith.Scl.chainWW
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                                              (Transcendence.Arith.Scl.RealTerm.eqGe (↑(1000000 : ℕ) : ℝ)
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ)
                                                  false (nat_lit 1000000) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ))))
                                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p)
                                                (Params.lower p).1))))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p127))
                                          (Transcendence.Arith.Scl.Pack.atomP _p126)
                                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                            (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                            (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ)
                                              false (nat_lit 1000) (nat_lit 1)
                                              (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                      (Eq.refl true))
                                    (Params.lower p).2.2.2))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999998)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p119))
                                    _p122 Transcendence.Arith.Scl.Rules.one_rule)))
                              (Eq.refl true))))
                        (Eq.refl true)))))))))))
    (Eq.refl true)
)
  · apply le_max_of_le_left
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (wx Q h)
    exact (
Classical.byContradiction
  fun
    (h :
      ¬(20 : ℝ) / ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
            Params.M p ^ (4 : ℕ) ≤
          ((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) ↦
  let _p0 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 861092624));
  let _p1 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)) _p0;
  let _p2 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) _p1;
  let _p3 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ)) _p2;
  let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p3;
  let _p5 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
      _p4;
  let _p6 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
      _p5;
  let _p7 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p6;
  let _p8 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
      _p7;
  let _p9 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1)) _p8;
  let _p10 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))) _p9;
  let _p11 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
      _p10;
  let _p12 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((20 : ℝ) / ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
          Params.M p ^ (4 : ℕ)))
      _p11;
  let _p13 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((20 : ℝ) * ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
      _p12;
  let _p14 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ))) _p13;
  let _p15 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
      _p14;
  let _p16 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p15;
  let _p17 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) _p16;
  let _p18 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (Params.M p)) _p17;
  let _p19 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
      _p18;
  let _p20 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 20) (nat_lit 1)) _p19;
  let _p21 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
      _p20;
  let _p22 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p21;
  let _p23 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) _p22;
  let _p24 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
      _p23;
  let _p25 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true
        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
      _p24;
  let _p26 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
      _p25;
  let _p27 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)) _p26;
  let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) _p27;
  let _p29 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)) _p28;
  let _p30 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))) _p29;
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
  let _p50 := Transcendence.Arith.Scl.Pack.atomP _p49;
  let _p51 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4000004));
  let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons (↑(1000000 : ℕ) : ℝ) _p51;
  let _p53 := Transcendence.Arith.Scl.Pack.full _p52;
  let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
  let _p55 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.m p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 20));
  let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)) _p55;
  let _p57 := Transcendence.Arith.Scl.Pack.full _p56;
  let _p58 := Transcendence.Arith.Scl.Pack.tail _p57;
  let _p59 := Transcendence.Arith.Scl.Pack.tail _p49;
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
  let _p75 := Transcendence.Arith.Scl.Pack.atomP _p47;
  let _p76 := Transcendence.Arith.Scl.Pack.atomP _p43;
  let _p77 := Transcendence.Arith.Scl.Pack.atomP _p42;
  let _p78 := Transcendence.Arith.Scl.Pack.atomM _p70;
  let _p79 := Transcendence.Arith.Scl.Pack.atomM _p43;
  let _p80 := Transcendence.Arith.Scl.Pack.atomM _p42;
  let _p81 := Transcendence.Arith.Scl.Pack.atomP _p37;
  let _p82 := Transcendence.Arith.Scl.Pack.atomM _p37;
  let _p83 :=
    Transcendence.Arith.Scl.Pack.Slots.cons (↑(Params.q p) : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4004));
  let _p84 := Transcendence.Arith.Scl.Pack.Slots.cons ((1000 : ℝ) * (↑(Params.q p) : ℝ)) _p83;
  let _p85 := Transcendence.Arith.Scl.Pack.full _p84;
  let _p86 := Transcendence.Arith.Scl.Pack.atomM _p85;
  let _p87 := Transcendence.Arith.Scl.Pack.tail _p85;
  let _p88 := Transcendence.Arith.Scl.Pack.atomP _p87;
  let _p89 := Transcendence.Arith.Scl.Pack.atomP _p48;
  let _p90 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      (Params.M p ^ (4 : ℕ) *
        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
      (Transcendence.Arith.Scl.Pack.nilB (nat_lit 84));
  let _p91 :=
    Transcendence.Arith.Scl.Pack.Slots.cons
      ((20 : ℝ) / ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
        Params.M p ^ (4 : ℕ))
      _p90;
  let _p92 := Transcendence.Arith.Scl.Pack.full _p91;
  let _p93 := Transcendence.Arith.Scl.Pack.tail _p92;
  Transcendence.Arith.Scl.Pack.finish
    (Transcendence.Arith.Scl.Pack.sum
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p34)
                  (Transcendence.Arith.Scl.Pack.addP _p50 (Transcendence.Arith.Scl.Pack.atomP _p33))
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
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                            (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                  (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                              (Transcendence.Arith.Scl.Pack.ofEqRev
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                  (Transcendence.Arith.Scl.Pack.atomM _p54))
                                (Transcendence.Arith.Scl.Pack.atomP _p53)
                                (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                  (nat_lit 1000000) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                            (Eq.refl true))
                          (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                        (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1))
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p56))
                        (Transcendence.Arith.Scl.Pack.atomM _p57) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 3)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.m p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p56))
                              (Transcendence.Arith.Scl.Pack.atomP _p58)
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
                                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                          (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Pack.sum
                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                (1 : ℝ)
                                                (Transcendence.Arith.Scl.Pack.zeroM
                                                  (Transcendence.Arith.Scl.Pack.envOf _p52))
                                                (Transcendence.Arith.Scl.Pack.atomP _p54)
                                                Transcendence.Arith.Scl.Rules.one_rule))
                                            (Transcendence.Arith.Scl.Pack.ofEqRev
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                              (↑(1000000 : ℕ) : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                                (Transcendence.Arith.Scl.Pack.atomM _p54))
                                              (Transcendence.Arith.Scl.Pack.atomP _p53)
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
                              (Transcendence.Arith.Scl.Pack.atomM _p58))
                            (Transcendence.Arith.Scl.Pack.atomP _p57)
                            (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))
                              (↑(Params.m p) : ℝ) false (nat_lit 4) (nat_lit 0)
                              (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑(Params.m p) : ℝ) false
                                (nat_lit 4) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))
                        (Eq.refl true))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 75432865)
                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32))
                  (Transcendence.Arith.Scl.Pack.atomP _p74) Transcendence.Arith.Scl.Rules.one_rule)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 75432865)
                (Transcendence.Arith.Scl.Pack.ofEqRev (1 : ℝ) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p74) (Transcendence.Arith.Scl.Pack.atomP _p70)
                  (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                    false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7551)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Pack.atomM _p59) (Transcendence.Arith.Scl.Pack.atomP _p71)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                    ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                    (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60)
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)))
                  (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p)) (nat_lit 60)
                    (Transcendence.Arith.Scl.Pack.atomM _p63))
                  (Transcendence.Arith.Scl.Pack.atomP _p64)
                  (Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                          (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7551)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500)
                    (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.B p) : ℝ) ^ (500 : ℕ)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ))
                    (nat_lit 500) (Transcendence.Arith.Scl.Pack.atomM _p49))
                  (Transcendence.Arith.Scl.Pack.atomP _p59)
                  (Transcendence.Arith.Scl.Rules.npowLit true (↑(Params.B p) : ℝ) (500 : ℕ) (Eq.refl true)).2.2.1)))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                  (Transcendence.Arith.Scl.Pack.atomM _p60) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p75)
                  (Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.L true
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)))
                  (Transcendence.Arith.Scl.Pack.atomM _p46) (Transcendence.Arith.Scl.Pack.atomM _p44)
                  (Transcendence.Arith.Scl.Rules.inv_rules true
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).1)))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 20) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p45)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p76) _p77)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Rules.L true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹))
                  (Transcendence.Arith.Scl.Pack.atomM _p41) (Transcendence.Arith.Scl.Pack.atomP _p44)
                  (Transcendence.Arith.Scl.Rules.compareEq true
                    ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                    (Transcendence.Arith.Scl.Rules.Scale.linear
                      ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false (nat_lit 1)
                      (nat_lit 0)
                      (Transcendence.Arith.Scl.Rules.Scale.left (1 : ℝ)
                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹ false
                        (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 22718335)
                (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true (2 : ℝ))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) _p78 _p76
                  (Transcendence.Arith.Scl.Rules.Scale.K2 true)))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 88744)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (nat_lit 594)
                    _p78)
                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 256) _p77)
                  (Transcendence.Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594)
                      (nat_lit 595) (Eq.refl true) (Eq.refl true)).1))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.neg
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                  (Transcendence.Arith.Scl.Rules.L true
                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                  (Transcendence.Arith.Scl.Pack.negM
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomP _p40))
                  (Transcendence.Arith.Scl.Pack.atomP _p41)
                  (Transcendence.Arith.Scl.Rules.inv_rules true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).1))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.atomM _p38) (Transcendence.Arith.Scl.Pack.atomP _p35)
                  (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)
                    ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.nat_mul ((4 : ℕ) * Params.m p) (Params.B p))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p36)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) _p76) _p77)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5)
                    (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true ((↑((4 : ℕ) * Params.m p) : ℝ) * (↑(Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L true
                      ((↑(Params.B p) : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ))))
                    (Transcendence.Arith.Scl.Pack.atomM _p35) (Transcendence.Arith.Scl.Pack.atomP _p34)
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
                        (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) (Params.m p))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                    (Transcendence.Arith.Scl.Pack.atomM _p73) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p76)
                    (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2)
                      (Eq.refl true)))))))))
      (Transcendence.Arith.Scl.Pack.sum
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3782911)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000000) (nat_lit 1))
                  (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p68)
                  (Transcendence.Arith.Scl.Pack.atomP _p72)
                  (Transcendence.Arith.Scl.Rules.Scale.liftUnit true (↑(1000000 : ℕ) : ℝ) false (nat_lit 1000000)
                    (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3782911)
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
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 6) _p79)
                    (Transcendence.Arith.Scl.Pack.atomM _p66))
                  (Transcendence.Arith.Scl.Pack.atomP _p68)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000000) (nat_lit 6) (nat_lit 2)
                    (nat_lit 15625) (Eq.refl true) (Eq.refl true)))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7167)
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
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)) (nat_lit 3) _p79)
                    (Transcendence.Arith.Scl.Pack.atomM _p65))
                  (Transcendence.Arith.Scl.Pack.atomP _p67)
                  (Transcendence.Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2)
                    (nat_lit 125) (Eq.refl true) (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3782911)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 15625) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 6) _p80)
                  (Transcendence.Arith.Scl.Pack.atomP _p66)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 15625) (nat_lit 6) (nat_lit 5)
                    (Eq.refl true))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7167)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1))
                  (Transcendence.Arith.Scl.Pack.scaleM
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1)) (nat_lit 3) _p80)
                  (Transcendence.Arith.Scl.Pack.atomP _p65)
                  (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
                    (Eq.refl true))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3782911)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(1000000 : ℕ) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p72)
                  _p81
                  (Transcendence.Arith.Scl.liftLe true (↑(1000000 : ℕ) : ℝ) (↑(Params.q p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                      (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                            (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                            (Transcendence.Arith.Scl.Pack.atomM _p54))
                          (Transcendence.Arith.Scl.Pack.atomP _p53)
                          (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                            (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                      (Eq.refl true))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 3775871)
                (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p) : ℝ)) _p82 _p50
                  (Transcendence.Arith.Scl.liftLe true (↑(Params.q p) : ℝ) (↑(Params.B p) : ℝ)
                    (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                        (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                              (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p54))
                            (Transcendence.Arith.Scl.Pack.atomP _p53)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7167)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p69) _p75
                  (Transcendence.Arith.Scl.liftLe true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                    (Params.lower p).2.2.2
                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                      ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p84)) _p86 (nat_lit 0)
                      (Transcendence.Arith.Scl.Pack.sum
                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (↑(Params.q p) : ℝ)
                            (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p84)) _p88
                            (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                              (↑(Params.q p) : ℝ)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                (↑(1000000 : ℕ) : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                      (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p54))
                                    (Transcendence.Arith.Scl.Pack.atomP _p53)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                      (nat_lit 1000000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                                (Eq.refl true))
                              (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))
                        (Transcendence.Arith.Scl.Pack.ofEqRev
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                          ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                          (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                            (Transcendence.Arith.Scl.Pack.atomM _p87))
                          (Transcendence.Arith.Scl.Pack.atomP _p85)
                          (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                            (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                            (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                              (nat_lit 1000) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                      (Eq.refl true))))))))
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true
                    ((20 : ℝ) /
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                      Params.M p ^ (4 : ℕ)))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true
                      ((20 : ℝ) *
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p ^ (4 : ℕ))))
                  (Transcendence.Arith.Scl.Pack.atomM _p62)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p61)
                    (Transcendence.Arith.Scl.Pack.atomP _p60))
                  ((Transcendence.Arith.Scl.Rules.mul_rules true
                                            ((20 : ℝ) /
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                            (Params.M p ^ (4 : ℕ))).2.2.2.2.2.2.2.2.2.2.1
                    (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                      (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                      ((20 : ℝ) /
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                        Params.M p ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                          (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                      (Transcendence.Arith.Scl.Asym.realNLe
                        ((20 : ℝ) /
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                          Params.M p ^ (4 : ℕ))
                        (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) h)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 10) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p39)
                  (Transcendence.Arith.Scl.Pack.addP _p81 (Transcendence.Arith.Scl.Pack.atomP _p36))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((10 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                        false (nat_lit 10) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (10 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 10)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                        (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                              (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p54))
                            (Transcendence.Arith.Scl.Pack.atomP _p53)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7167)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Rules.L true ((1000 : ℝ) * (↑(Params.q p) : ℝ)))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.q p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1)) _p82
                    (Transcendence.Arith.Scl.Pack.atomM _p67))
                  (Transcendence.Arith.Scl.Pack.atomP _p69)
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (↑(Params.q p) : ℝ)
                        false (nat_lit 1000) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false (nat_lit 1000)
                          (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero (↑(1000000 : ℕ) : ℝ)
                      (↑(Params.q p) : ℝ)
                      (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                        (↑(1000000 : ℕ) : ℝ)
                        (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                        (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                              (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                          (Transcendence.Arith.Scl.Pack.ofEqRev
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ)) (↑(1000000 : ℕ) : ℝ)
                            (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                              (Transcendence.Arith.Scl.Pack.atomM _p54))
                            (Transcendence.Arith.Scl.Pack.atomP _p53)
                            (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                              (nat_lit 1000000) (nat_lit 0) (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                        (Eq.refl true))
                      (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1)))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7551)
                (Transcendence.Arith.Scl.Pack.ofLE
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.B p ^ (500 : ℕ)) : ℝ))
                  (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p71)
                  _p89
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
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                              (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                    (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofEqRev
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                  (↑(1000000 : ℕ) : ℝ)
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                    (Transcendence.Arith.Scl.Pack.atomM _p54))
                                  (Transcendence.Arith.Scl.Pack.atomP _p53)
                                  (Transcendence.Arith.Scl.Rules.Scale.linear (↑(1000000 : ℕ) : ℝ) (1 : ℝ) false
                                    (nat_lit 1000000) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (1000000 : ℕ)))))
                              (Eq.refl true))
                            (Transcendence.Arith.Scl.Asym.natLe (1000000 : ℕ) (Params.q p) (Params.lower p).1))
                          (Transcendence.Arith.Scl.Asym.natLe (Params.q p) (Params.B p) (Params.lower p).2.1)))
                      (Transcendence.Arith.Scl.RealTerm.eqGe (↑(Params.B p ^ (500 : ℕ)) : ℝ)
                        ((↑(Params.B p) : ℝ) ^ (500 : ℕ))
                        (Transcendence.Arith.Scl.Rules.nat_pow (Params.B p) (500 : ℕ)))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true
                    ((20 : ℝ) *
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                  (Transcendence.Arith.Scl.RealTerm.add
                    (Transcendence.Arith.Scl.Rules.L true
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 20) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p61)
                  (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p46)
                    (Transcendence.Arith.Scl.Pack.atomP _p45))
                  ((Transcendence.Arith.Scl.Rules.Scale.lift true
                        ((20 : ℝ) *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                        ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                        false (nat_lit 20) (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.Scale.left (20 : ℝ)
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                          false (nat_lit 20) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20)))
                        (Eq.refl true)).1
                    (Transcendence.Arith.Scl.RealTerm.notLe
                      ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                      Transcendence.Arith.Scl.RealTerm.zero
                      (Transcendence.Arith.Scl.revLe
                        (Transcendence.Arith.Scl.RealTerm.le
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                          Transcendence.Arith.Scl.RealTerm.zero)
                        (Params.M p ^ (4 : ℕ) *
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                        Transcendence.Arith.Scl.RealTerm.zero
                        ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ))
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹).2.2.2.2.2.1
                          (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                              (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Params.M p ^ (4 : ℕ) *
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p91))
                          (Transcendence.Arith.Scl.Pack.atomM _p93) (nat_lit 19)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                              ((20 : ℝ) /
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                Params.M p ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p91))
                              (Transcendence.Arith.Scl.Pack.atomP _p92)
                              (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                                ((20 : ℝ) /
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                  Params.M p ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                                    (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                                (Transcendence.Arith.Scl.Asym.realNLe
                                  ((20 : ℝ) /
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    Params.M p ^ (4 : ℕ))
                                  (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) h)))
                            (Transcendence.Arith.Scl.Pack.ofEq
                              ((20 : ℝ) /
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                Params.M p ^ (4 : ℕ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20)
                                (Params.M p ^ (4 : ℕ) *
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                              (Transcendence.Arith.Scl.Pack.atomM _p92)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 20)
                                (Transcendence.Arith.Scl.Pack.atomP _p93))
                              (Transcendence.Arith.Scl.Monomial.Proof.dist (Params.M p ^ (4 : ℕ))
                                ((20 : ℝ) *
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20)
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                ((20 : ℝ) /
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                  Params.M p ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20)
                                  (Params.M p ^ (4 : ℕ) *
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                (Transcendence.Arith.Scl.Monomial.Proof.join
                                  (Params.M p ^ (4 : ℕ) *
                                    ((20 : ℝ) *
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                  ((20 : ℝ) /
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    Params.M p ^ (4 : ℕ))
                                  ((20 : ℝ) *
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                    (Params.M p ^ (4 : ℕ) * (1 : ℝ)))
                                  (Transcendence.Arith.Scl.Monomial.Proof.merge (Params.M p ^ (4 : ℕ))
                                    ((20 : ℝ) *
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                    (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                    ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                      (1 : ℝ))
                                    ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                      (Params.M p ^ (4 : ℕ) * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single (Params.M p ^ (4 : ℕ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single
                                      ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                    (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                      ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                      (Params.M p ^ (4 : ℕ) * (1 : ℝ)) (1 : ℝ) (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.right (Params.M p ^ (4 : ℕ) * (1 : ℝ)))))
                                  (Transcendence.Arith.Scl.Monomial.Proof.merge
                                    ((20 : ℝ) *
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                    (Params.M p ^ (4 : ℕ))
                                    ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                      (1 : ℝ))
                                    (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                    ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                      (Params.M p ^ (4 : ℕ) * (1 : ℝ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single
                                      ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                    (Transcendence.Arith.Scl.Monomial.Proof.single (Params.M p ^ (4 : ℕ)))
                                    (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                      ((20 : ℝ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                      (1 : ℝ) (Params.M p ^ (4 : ℕ) * (1 : ℝ)) (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                      (Transcendence.Arith.Scl.Monomial.Proof.left (Params.M p ^ (4 : ℕ) * (1 : ℝ))))))
                                (Transcendence.Arith.Scl.Monomial.Proof.scale (Params.M p ^ (4 : ℕ)) (nat_lit 20)
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                  (Params.M p ^ (4 : ℕ) *
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                  (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                    (Params.M p ^ (4 : ℕ) *
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)))
                                (Transcendence.Arith.Scl.Rules.Scale.linear
                                  ((20 : ℝ) *
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                  false (nat_lit 20) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Rules.Scale.left (20 : ℝ)
                                    ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                    false (nat_lit 20) (nat_lit 1)
                                    (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20)))))))
                          (Eq.refl true)))))))
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                (Transcendence.Arith.Scl.Pack.ofEq
                  (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑(Params.m p) : ℝ)))
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                  (Transcendence.Arith.Scl.Pack.atomM _p33)
                  (Transcendence.Arith.Scl.Pack.addP _p89 (Transcendence.Arith.Scl.Pack.atomP _p73))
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
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                      (Transcendence.Arith.Scl.Pack.atomP _p54) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                    (↑(1000000 : ℕ) : ℝ)
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p54))
                                    (Transcendence.Arith.Scl.Pack.atomP _p53)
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
              (Transcendence.Arith.Scl.Pack.mul (nat_lit 7679)
                (Transcendence.Arith.Scl.Pack.ofEqRev
                  (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)))
                  (Transcendence.Arith.Scl.Rules.L true ((↑(Params.m p) : ℝ) * Params.M p))
                  (Transcendence.Arith.Scl.Pack.addM (Transcendence.Arith.Scl.Rules.L true (↑(Params.m p) : ℝ))
                    (Transcendence.Arith.Scl.Rules.L true (Params.M p)) (Transcendence.Arith.Scl.Pack.atomM _p48)
                    (Transcendence.Arith.Scl.Pack.atomM _p47))
                  (Transcendence.Arith.Scl.Pack.atomP _p63)
                  ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).2.2.2.2.2.2.2.2.2.2.1
                    ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Params.m p) : ℝ) (Params.M p)).1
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
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                  (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52))
                                        (Transcendence.Arith.Scl.Pack.atomP _p54)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                      (↑(1000000 : ℕ) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                        (Transcendence.Arith.Scl.Pack.atomM _p54))
                                      (Transcendence.Arith.Scl.Pack.atomP _p53)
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
                      (Transcendence.Arith.Scl.RealTerm.notLe (Params.M p) Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.revEq
                          (Transcendence.Arith.Scl.RealTerm.le (Params.M p) Transcendence.Arith.Scl.RealTerm.zero)
                          (Params.M p ^ (4 : ℕ)) Transcendence.Arith.Scl.RealTerm.zero
                          ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.2
                            (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                              ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                              (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p84)) _p86
                                (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                    (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                      (↑(Params.q p) : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p84))
                                      _p88 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                  (Transcendence.Arith.Scl.Pack.ofEqRev
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                    ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                      (Transcendence.Arith.Scl.Pack.atomM _p87))
                                    (Transcendence.Arith.Scl.Pack.atomP _p85)
                                    (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                      (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                        (nat_lit 1000) (nat_lit 1)
                                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                (Eq.refl true))
                              (Params.lower p).2.2.2))
                          (Transcendence.Arith.Scl.RealTerm.notLe (Params.M p ^ (4 : ℕ))
                            Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.revEq
                              (Transcendence.Arith.Scl.RealTerm.le (Params.M p ^ (4 : ℕ))
                                Transcendence.Arith.Scl.RealTerm.zero)
                              ((20 : ℝ) /
                                  ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                Params.M p ^ (4 : ℕ))
                              Transcendence.Arith.Scl.RealTerm.zero
                              ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                      ((20 : ℝ) /
                                                        ((1 : ℝ) /
                                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                                      (Params.M p ^ (4 : ℕ))).2.2.2.2.2.2.2.2.2.1
                                (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                    (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                              (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                                ((20 : ℝ) /
                                    ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                  Params.M p ^ (4 : ℕ))
                                (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                                    (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                                (Transcendence.Arith.Scl.Asym.realNLe
                                  ((20 : ℝ) /
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    Params.M p ^ (4 : ℕ))
                                  (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) h))))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                  (Transcendence.Arith.Scl.Pack.ofLT
                    (Transcendence.Arith.Scl.Rules.L true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)))
                    (Transcendence.Arith.Scl.Rules.L true
                      ((20 : ℝ) /
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                        Params.M p ^ (4 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.atomM _p64) (Transcendence.Arith.Scl.Pack.atomP _p62)
                    (Transcendence.Arith.Scl.liftLt true (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                      ((20 : ℝ) /
                          ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                        Params.M p ^ (4 : ℕ))
                      (Transcendence.Arith.Scl.Asym.realNLe
                        ((20 : ℝ) /
                            ((1 : ℝ) / ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                          Params.M p ^ (4 : ℕ))
                        (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) h)
                      ((Transcendence.Arith.Scl.Rules.npowLit true ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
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
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p52))
                                      (Transcendence.Arith.Scl.Pack.atomM _p53) (nat_lit 0)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.mul (nat_lit 999999)
                                          (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                            (1 : ℝ)
                                            (Transcendence.Arith.Scl.Pack.zeroM
                                              (Transcendence.Arith.Scl.Pack.envOf _p52))
                                            (Transcendence.Arith.Scl.Pack.atomP _p54)
                                            Transcendence.Arith.Scl.Rules.one_rule))
                                        (Transcendence.Arith.Scl.Pack.ofEqRev
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (1 : ℝ))
                                          (↑(1000000 : ℕ) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1000000)
                                            (Transcendence.Arith.Scl.Pack.atomM _p54))
                                          (Transcendence.Arith.Scl.Pack.atomP _p53)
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
                          (Transcendence.Arith.Scl.RealTerm.notLe (Params.M p) Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.revEq
                              (Transcendence.Arith.Scl.RealTerm.le (Params.M p) Transcendence.Arith.Scl.RealTerm.zero)
                              (Params.M p ^ (4 : ℕ)) Transcendence.Arith.Scl.RealTerm.zero
                              ((Transcendence.Arith.Scl.Rules.npowLit true (Params.M p) (4 : ℕ) (Eq.refl true)).2.2.2
                                (Transcendence.Arith.Scl.chainWW Transcendence.Arith.Scl.RealTerm.zero
                                  ((1000 : ℝ) * (↑(Params.q p) : ℝ)) (Params.M p)
                                  (Transcendence.Arith.Scl.Pack.concludeLE Transcendence.Arith.Scl.RealTerm.zero
                                    ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p84)) _p86
                                    (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 999)
                                        (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(Params.q p) : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p84))
                                          _p88 (Transcendence.Arith.Scl.Rules.nat_rules (Params.q p)).1))
                                      (Transcendence.Arith.Scl.Pack.ofEqRev
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (↑(Params.q p) : ℝ))
                                        ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM (↑(Params.q p) : ℝ) (nat_lit 1000)
                                          (Transcendence.Arith.Scl.Pack.atomM _p87))
                                        (Transcendence.Arith.Scl.Pack.atomP _p85)
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((1000 : ℝ) * (↑(Params.q p) : ℝ))
                                          (↑(Params.q p) : ℝ) false (nat_lit 1000) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (1000 : ℝ) (↑(Params.q p) : ℝ) false
                                            (nat_lit 1000) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))
                                    (Eq.refl true))
                                  (Params.lower p).2.2.2))
                              (Transcendence.Arith.Scl.RealTerm.notLe (Params.M p ^ (4 : ℕ))
                                Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.revEq
                                  (Transcendence.Arith.Scl.RealTerm.le (Params.M p ^ (4 : ℕ))
                                    Transcendence.Arith.Scl.RealTerm.zero)
                                  ((20 : ℝ) /
                                      ((1 : ℝ) /
                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                    Params.M p ^ (4 : ℕ))
                                  Transcendence.Arith.Scl.RealTerm.zero
                                  ((Transcendence.Arith.Scl.Rules.mul_rules true
                                                          ((20 : ℝ) /
                                                            ((1 : ℝ) /
                                                              ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                                (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))))
                                                          (Params.M p ^ (4 : ℕ))).2.2.2.2.2.2.2.2.2.1
                                    (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                        (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                                  (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                    (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                                    ((20 : ℝ) /
                                        ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                      Params.M p ^ (4 : ℕ))
                                    (Transcendence.Arith.Scl.Rules.powEvenRules ((↑(Params.m p) : ℝ) * Params.M p)
                                        (60 : ℕ) (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                                    (Transcendence.Arith.Scl.Asym.realNLe
                                      ((20 : ℝ) /
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                        Params.M p ^ (4 : ℕ))
                                      (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) h)))))))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 127)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L true
                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L true ((10 : ℝ) * (↑(Params.q p) : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomM _p40)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p39)
                      (Transcendence.Arith.Scl.Pack.atomP _p38))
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
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))).2.2.2.2
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                            ((1 : ℝ) * ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                            ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹
                            (Transcendence.Arith.Scl.RealTerm.notLe
                              ((1 : ℝ) *
                                ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                              Transcendence.Arith.Scl.RealTerm.zero
                              (Transcendence.Arith.Scl.revLe
                                (Transcendence.Arith.Scl.RealTerm.le
                                  ((1 : ℝ) *
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))⁻¹)
                                  Transcendence.Arith.Scl.RealTerm.zero)
                                ((1 : ℝ) /
                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                Transcendence.Arith.Scl.RealTerm.zero
                                (Transcendence.Arith.Scl.Rules.inv_rules true
                                          ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))).2.2.2.2
                                (Transcendence.Arith.Scl.RealTerm.notLe
                                  ((1 : ℝ) /
                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) * (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                  Transcendence.Arith.Scl.RealTerm.zero
                                  (Transcendence.Arith.Scl.revLe
                                    (Transcendence.Arith.Scl.RealTerm.le
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                      Transcendence.Arith.Scl.RealTerm.zero)
                                    (Params.M p ^ (4 : ℕ) *
                                      ((1 : ℝ) /
                                          ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                            (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                    Transcendence.Arith.Scl.RealTerm.zero
                                    ((Transcendence.Arith.Scl.Rules.mul_rules true (Params.M p ^ (4 : ℕ))
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹).2.2.2.2.2.1
                                      (Transcendence.Arith.Scl.Rules.powEvenRules (Params.M p) (4 : ℕ)
                                          (Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1)
                                    (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                      (Params.M p ^ (4 : ℕ) *
                                        ((1 : ℝ) /
                                            ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                              (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                      (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p91))
                                      (Transcendence.Arith.Scl.Pack.atomM _p93) (nat_lit 19)
                                      (Transcendence.Arith.Scl.Pack.sum
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                          ((20 : ℝ) /
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                            Params.M p ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p91))
                                          (Transcendence.Arith.Scl.Pack.atomP _p92)
                                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                            (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ))
                                            ((20 : ℝ) /
                                                ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                              Params.M p ^ (4 : ℕ))
                                            (Transcendence.Arith.Scl.Rules.powEvenRules
                                                ((↑(Params.m p) : ℝ) * Params.M p) (60 : ℕ)
                                                (Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1
                                            (Transcendence.Arith.Scl.Asym.realNLe
                                              ((20 : ℝ) /
                                                  ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                Params.M p ^ (4 : ℕ))
                                              (((↑(Params.m p) : ℝ) * Params.M p) ^ (60 : ℕ)) h)))
                                        (Transcendence.Arith.Scl.Pack.ofEq
                                          ((20 : ℝ) /
                                              ((1 : ℝ) /
                                                ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                  (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                            Params.M p ^ (4 : ℕ))
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20)
                                            (Params.M p ^ (4 : ℕ) *
                                              ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                          (Transcendence.Arith.Scl.Pack.atomM _p92)
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 20)
                                            (Transcendence.Arith.Scl.Pack.atomP _p93))
                                          (Transcendence.Arith.Scl.Monomial.Proof.dist (Params.M p ^ (4 : ℕ))
                                            ((20 : ℝ) *
                                              ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20)
                                              ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                            ((20 : ℝ) /
                                                ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                              Params.M p ^ (4 : ℕ))
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20)
                                              (Params.M p ^ (4 : ℕ) *
                                                ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                            (Transcendence.Arith.Scl.Monomial.Proof.join
                                              (Params.M p ^ (4 : ℕ) *
                                                ((20 : ℝ) *
                                                  ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                              ((20 : ℝ) /
                                                  ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ))) *
                                                Params.M p ^ (4 : ℕ))
                                              ((20 : ℝ) *
                                                  ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                                (Params.M p ^ (4 : ℕ) * (1 : ℝ)))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge (Params.M p ^ (4 : ℕ))
                                                ((20 : ℝ) *
                                                  ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                                (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                                ((20 : ℝ) *
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                                  (1 : ℝ))
                                                ((20 : ℝ) *
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                                  (Params.M p ^ (4 : ℕ) * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (Params.M p ^ (4 : ℕ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  ((20 : ℝ) *
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                                  ((20 : ℝ) *
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                                  (Params.M p ^ (4 : ℕ) * (1 : ℝ)) (1 : ℝ)
                                                  (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.right
                                                    (Params.M p ^ (4 : ℕ) * (1 : ℝ)))))
                                              (Transcendence.Arith.Scl.Monomial.Proof.merge
                                                ((20 : ℝ) *
                                                  ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                                (Params.M p ^ (4 : ℕ))
                                                ((20 : ℝ) *
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                                  (1 : ℝ))
                                                (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                                ((20 : ℝ) *
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹ *
                                                  (Params.M p ^ (4 : ℕ) * (1 : ℝ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single
                                                  ((20 : ℝ) *
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹))
                                                (Transcendence.Arith.Scl.Monomial.Proof.single (Params.M p ^ (4 : ℕ)))
                                                (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                                  ((20 : ℝ) *
                                                    ((1 : ℝ) /
                                                        ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                          (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                                  (1 : ℝ) (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                                  (Params.M p ^ (4 : ℕ) * (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Monomial.Proof.left
                                                    (Params.M p ^ (4 : ℕ) * (1 : ℝ))))))
                                            (Transcendence.Arith.Scl.Monomial.Proof.scale (Params.M p ^ (4 : ℕ))
                                              (nat_lit 20)
                                              ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                              (Params.M p ^ (4 : ℕ) *
                                                ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                              (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                                (Params.M p ^ (4 : ℕ) *
                                                  ((1 : ℝ) /
                                                      ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                        (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)))
                                            (Transcendence.Arith.Scl.Rules.Scale.linear
                                              ((20 : ℝ) *
                                                ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹)
                                              ((1 : ℝ) /
                                                  ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                    (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                              false (nat_lit 20) (nat_lit 0)
                                              (Transcendence.Arith.Scl.Rules.Scale.left (20 : ℝ)
                                                ((1 : ℝ) /
                                                    ((10 : ℝ) * (↑(Params.q p) : ℝ) *
                                                      (↑((4 : ℕ) * Params.m p * Params.B p) : ℝ)))⁻¹
                                                false (nat_lit 20) (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20)))))))
                                      (Eq.refl true))))))
                            (Transcendence.Arith.Scl.RealTerm.eqLe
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
                                  (nat_lit 1) (nat_lit 1) Transcendence.Arith.Scl.Rules.Scale.one)))))))))))))))
    (Eq.refl true)
)

theorem Grid.peel
    (hu : ∀ P, 0 ≤ u P) (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P) :
    PeelGeom p u g.fan.inside g.time g.ends c.h where
  nonneg _ := le_max_right _ _
  add P Q := by
    unfold Frame.h
    rw [c.ell_add, mul_add]
    exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  wall := c.h_wall
  letter P := by
    by_cases h : c.Ix.interior P
    · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.ell_bit h).2).trans (hu P))
        (hu P)
    · exact (c.h_wall P).trans (wx P h)
  read i hi P hp := by
    have hw := g.end_inside hi hp
    have h := c.ell_output hw
    apply le_max_of_le_left
    linarith only [h, mul_le_mul_of_nonneg_right
      (show 1 / 10 ≤ 1 - 2 * ρ p by linarith only [rates p]) hw.1.le]
  slow src dst fast P Q hs hd := by
    have h0 := le_max_of_le_left (c := p.V * Q 0) (hu Q)
    refine max_le ?_ h0
    by_cases he : 0 < c.ell (P + Q)
    · refine le_trans ?_ (c.pay wx Q)
      rw [mul_assoc, div_mul_eq_mul_div]
      apply (le_div_iff₀ (rates p).2.2.1).mpr
      have cover := g.fan.inside_subset_cover
      linarith only [g.control_fast (cover _ hs) (cover _ hd) fast he]
    · linarith only [he, h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
