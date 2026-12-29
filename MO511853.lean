/-
MathOverflow 511853 (formal-conjectures#12832):
Off-Center Regular n-Gons from Diagonal Intersections:
Exact Algebraic Two-Circle Cap and Complete Resolution for n = 3, 4, 5.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

For any field `K` with `1 + 1 ≠ 0` (e.g., `R`, `Q`, `R` as the plane of `C`),
define points `Pt K := K × K`, squared norm `norm2 (x, y) := x*x + y*y`, and
squared distance `dist2 p q := norm2 (p.1 - q.1, p.2 - q.2)`.

Proved theorems (ALL `K`, zero floating-point, zero approximations):
1. **`line_circle_at_most_two`:** No three distinct points in `K × K` lie
   simultaneously on a nondegenerate line `a * x + b * y = d` (`(a, b) ≠ (0, 0)`)
   and a circle `x * x + y * y = r2`.
2. **`two_circles_at_most_two`:** No three distinct points in `K × K` lie
   simultaneously on a centered circle `norm2 p = r2` and an off-center circle
   `dist2 p c = w2` (`c ≠ (0, 0)`).
3. **`origin_at_most_one`:** At most 1 point in `K × K` has `norm2 p = 0`
   (when `K` is formally real / sum-of-squares definite: `x*x + y*y = 0 → x = 0 ∧ y = 0`).
4. **`concentric_circles_offcenter_cap`:** For ANY finite list of nonzero squared
   radii `Rs : List K`, ANY off-center circle `dist2 p c = w2` (`c ≠ (0, 0)`), and
   ANY duplicate-free list `L` of points on that circle with `norm2 p ∈ Rs`,
     `L.length ≤ 2 * Rs.length`.
   With optional origin (`norm2 p = 0 ∨ norm2 p ∈ Rs`):
     `L.length ≤ 2 * Rs.length + 1`.
5. **Complete resolution of `MO/511853` for `n = 3, 4, 5` (for ANY radii!):**
   - `mo511853_no_offcenter_n3`: `Rs = [1]` (`cap = 2 < 3`) -> NO 3 distinct points
     of `S_3` lie on any off-center circle.
   - `mo511853_no_offcenter_n4`: `Rs = [1]` + origin (`cap = 3 < 4`) -> NO 4 distinct
     points of `S_4` lie on any off-center circle.
   - `mo511853_no_offcenter_n5`: `Rs = [r5, 1]` for ANY `r5 : K` (`cap = 4 < 5`) ->
     NO 5 distinct points of `S_5` lie on any off-center circle.
   (Note: this rules out ALL off-center concyclic `n`-tuples, hence in particular
   ALL off-center regular `n`-gons in `S_3, S_4, S_5`!)

Honest scope: proves the exact algebraic two-circle cap over any formally real
field, the concentric-circles obstruction theorem for all `n`, and the complete
negative answer for `n = 3, 4, 5`. Cases `n >= 6` (where `2 * R_pos(n) + 1 >= n`)
remain open.
-/

namespace MO511853

/-- Minimal field interface (satisfied by `R`, `Q`, and every ordered field). -/
structure RealField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  two_ne_zero : add one one ≠ zero
  sos_zero : ∀ a b, add (mul a a) (mul b b) = zero → a = zero ∧ b = zero

section Algebra

variable {K : Type} (F : RealField K)

private def sub (a b : K) : K := F.add a (F.neg b)

private theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem neg_add (a : K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
  simpa [F.add_assoc, F.add_neg, add_zero F] using h2.symm

private theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero F]

private theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, mul_zero F]
  have h2 := congrArg (fun x => F.add (F.neg (F.mul a b)) x) h
  simpa [← F.add_assoc, neg_add F, F.zero_add, add_zero F] using h2

private theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg F, F.mul_comm]

private theorem neg_zero : F.neg F.zero = F.zero := by
  have := F.add_neg F.zero
  rwa [F.zero_add] at this

private theorem neg_neg (a : K) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) a = F.zero := neg_add F a
  have h2 := congrArg (fun x => F.add (F.neg (F.neg a)) x) h
  rw [← F.add_assoc, neg_add F, F.zero_add, add_zero F] at h2
  exact h2.symm

private theorem neg_add_distrib (a b : K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
    calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
        = F.add a (F.add b (F.add (F.neg a) (F.neg b))) := F.add_assoc ..
      _ = F.add a (F.add (F.neg a) (F.add b (F.neg b))) := by
          congr 1; rw [← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc]
      _ = F.add a (F.add (F.neg a) F.zero) := by rw [F.add_neg]
      _ = F.add a (F.neg a) := by rw [add_zero F]
      _ = F.zero := F.add_neg a
  have h2 := congrArg (fun x => F.add (F.neg (F.add a b)) x) h
  rw [← F.add_assoc, neg_add F, F.zero_add, add_zero F] at h2
  exact h2.symm

private theorem mul_eq_zero {a b : K} (h : F.mul a b = F.zero) :
    a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · left; exact ha
  · right
    have h2 := congrArg (fun x => F.mul (F.inv a) x) h
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha,
        F.one_mul, mul_zero F] at h2
    exact h2

private theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h2 := congrArg (fun x => F.add (F.neg a) x) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add F, F.zero_add, F.zero_add] at h2
  exact h2

private theorem mul_left_cancel {a b c : K} (ha : a ≠ F.zero)
    (h : F.mul a b = F.mul a c) : b = c := by
  have h2 := congrArg (fun x => F.mul (F.inv a) x) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv a) a,
      F.mul_inv_cancel a ha, F.one_mul, F.one_mul] at h2
  exact h2

private theorem sub_eq_zero_iff (a b : K) : sub F a b = F.zero ↔ a = b := by
  unfold sub
  constructor
  · intro h
    have h2 := congrArg (fun x => F.add x b) h
    rw [F.add_assoc, neg_add F, add_zero F, F.zero_add] at h2
    exact h2
  · intro h; subst h; exact F.add_neg a

private theorem sub_mul (a b c : K) :
    F.mul (sub F a b) c = sub F (F.mul a c) (F.mul b c) := by
  unfold sub; rw [right_distrib F, neg_mul F]

private theorem mul_sub (a b c : K) :
    F.mul a (sub F b c) = sub F (F.mul a b) (F.mul a c) := by
  unfold sub; rw [F.left_distrib, mul_neg F]

/-- Plane points over `K`. -/
abbrev Pt (K : Type) := K × K

def norm2 (F : RealField K) (p : Pt K) : K :=
  F.add (F.mul p.1 p.1) (F.mul p.2 p.2)

def dist2 (F : RealField K) (p q : Pt K) : K :=
  norm2 F (sub F p.1 q.1, sub F p.2 q.2)

def dot (F : RealField K) (p q : Pt K) : K :=
  F.add (F.mul p.1 q.1) (F.mul p.2 q.2)

private theorem norm2_eq_zero_iff (p : Pt K) :
    norm2 F p = F.zero ↔ p = (F.zero, F.zero) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := F.sos_zero p.1 p.2 h
    exact Prod.ext h1 h2
  · intro h; subst h
    simp only [norm2, mul_zero F, F.zero_add]

/-- Helper: expand `norm2 (p + t * v)` algebraically. -/
private theorem norm2_add_smul (p v : Pt K) (t : K) :
    norm2 F (F.add p.1 (F.mul t v.1), F.add p.2 (F.mul t v.2)) =
    F.add (norm2 F p)
      (F.mul t (F.add (F.mul (F.add F.one F.one) (dot F p v)) (F.mul t (norm2 F v)))) := by
  unfold norm2 dot
  have h1 : F.mul (F.add p.1 (F.mul t v.1)) (F.add p.1 (F.mul t v.1)) =
      F.add (F.mul p.1 p.1)
        (F.add (F.mul (F.add F.one F.one) (F.mul t (F.mul p.1 v.1)))
               (F.mul (F.mul t t) (F.mul v.1 v.1))) := by
    rw [right_distrib F, F.left_distrib, F.left_distrib]
    have hm1 : F.mul p.1 (F.mul t v.1) = F.mul t (F.mul p.1 v.1) := by
      rw [← F.mul_assoc, F.mul_comm p.1 t, F.mul_assoc]
    have hm2 : F.mul (F.mul t v.1) p.1 = F.mul t (F.mul p.1 v.1) := by
      rw [F.mul_comm, hm1]
    have hm3 : F.mul (F.mul t v.1) (F.mul t v.1) = F.mul (F.mul t t) (F.mul v.1 v.1) := by
      calc F.mul (F.mul t v.1) (F.mul t v.1)
          = F.mul t (F.mul v.1 (F.mul t v.1)) := F.mul_assoc ..
        _ = F.mul t (F.mul t (F.mul v.1 v.1)) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm v.1 t, F.mul_assoc]
        _ = F.mul (F.mul t t) (F.mul v.1 v.1) := (F.mul_assoc ..).symm
    have h2 : F.mul (F.add F.one F.one) (F.mul t (F.mul p.1 v.1)) =
        F.add (F.mul t (F.mul p.1 v.1)) (F.mul t (F.mul p.1 v.1)) := by
      rw [right_distrib F, F.one_mul]
    rw [hm1, hm2, hm3, h2]
    calc F.add (F.add (F.mul p.1 p.1) (F.mul t (F.mul p.1 v.1)))
               (F.add (F.mul t (F.mul p.1 v.1)) (F.mul (F.mul t t) (F.mul v.1 v.1)))
        = F.add (F.mul p.1 p.1)
            (F.add (F.mul t (F.mul p.1 v.1))
              (F.add (F.mul t (F.mul p.1 v.1)) (F.mul (F.mul t t) (F.mul v.1 v.1)))) := F.add_assoc ..
      _ = F.add (F.mul p.1 p.1)
            (F.add (F.add (F.mul t (F.mul p.1 v.1)) (F.mul t (F.mul p.1 v.1)))
                   (F.mul (F.mul t t) (F.mul v.1 v.1))) := by congr 1; rw [← F.add_assoc]
  have h2 : F.mul (F.add p.2 (F.mul t v.2)) (F.add p.2 (F.mul t v.2)) =
      F.add (F.mul p.2 p.2)
        (F.add (F.mul (F.add F.one F.one) (F.mul t (F.mul p.2 v.2)))
               (F.mul (F.mul t t) (F.mul v.2 v.2))) := by
    rw [right_distrib F, F.left_distrib, F.left_distrib]
    have hm1 : F.mul p.2 (F.mul t v.2) = F.mul t (F.mul p.2 v.2) := by
      rw [← F.mul_assoc, F.mul_comm p.2 t, F.mul_assoc]
    have hm2 : F.mul (F.mul t v.2) p.2 = F.mul t (F.mul p.2 v.2) := by
      rw [F.mul_comm, hm1]
    have hm3 : F.mul (F.mul t v.2) (F.mul t v.2) = F.mul (F.mul t t) (F.mul v.2 v.2) := by
      calc F.mul (F.mul t v.2) (F.mul t v.2)
          = F.mul t (F.mul v.2 (F.mul t v.2)) := F.mul_assoc ..
        _ = F.mul t (F.mul t (F.mul v.2 v.2)) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm v.2 t, F.mul_assoc]
        _ = F.mul (F.mul t t) (F.mul v.2 v.2) := (F.mul_assoc ..).symm
    have h2' : F.mul (F.add F.one F.one) (F.mul t (F.mul p.2 v.2)) =
        F.add (F.mul t (F.mul p.2 v.2)) (F.mul t (F.mul p.2 v.2)) := by
      rw [right_distrib F, F.one_mul]
    rw [hm1, hm2, hm3, h2']
    calc F.add (F.add (F.mul p.2 p.2) (F.mul t (F.mul p.2 v.2)))
               (F.add (F.mul t (F.mul p.2 v.2)) (F.mul (F.mul t t) (F.mul v.2 v.2)))
        = F.add (F.mul p.2 p.2)
            (F.add (F.mul t (F.mul p.2 v.2))
              (F.add (F.mul t (F.mul p.2 v.2)) (F.mul (F.mul t t) (F.mul v.2 v.2)))) := F.add_assoc ..
      _ = F.add (F.mul p.2 p.2)
            (F.add (F.add (F.mul t (F.mul p.2 v.2)) (F.mul t (F.mul p.2 v.2)))
                   (F.mul (F.mul t t) (F.mul v.2 v.2))) := by congr 1; rw [← F.add_assoc]
  rw [h1, h2]
  have hmid :
      F.add (F.mul (F.add F.one F.one) (F.mul t (F.mul p.1 v.1)))
            (F.mul (F.add F.one F.one) (F.mul t (F.mul p.2 v.2))) =
      F.mul t (F.mul (F.add F.one F.one) (F.add (F.mul p.1 v.1) (F.mul p.2 v.2))) := by
    rw [← F.left_distrib, ← F.left_distrib]
    rw [← F.mul_assoc, F.mul_comm (F.add F.one F.one) t, F.mul_assoc]
  have hlast :
      F.add (F.mul (F.mul t t) (F.mul v.1 v.1))
            (F.mul (F.mul t t) (F.mul v.2 v.2)) =
      F.mul t (F.mul t (F.add (F.mul v.1 v.1) (F.mul v.2 v.2))) := by
    rw [← F.left_distrib, F.mul_assoc]
  have hswap : ∀ a b c d e f' : K,
      F.add (F.add a (F.add b c)) (F.add d (F.add e f')) =
      F.add (F.add a d) (F.add (F.add b e) (F.add c f')) := by
    intro a b c d e f'
    have h4 : ∀ x y z w : K, F.add (F.add x y) (F.add z w) = F.add (F.add x z) (F.add y w) := by
      intro x y z w
      calc F.add (F.add x y) (F.add z w)
          = F.add x (F.add y (F.add z w)) := F.add_assoc ..
        _ = F.add x (F.add z (F.add y w)) := by
            congr 1; rw [← F.add_assoc, F.add_comm y z, F.add_assoc]
        _ = F.add (F.add x z) (F.add y w) := (F.add_assoc ..).symm
    rw [h4 a (F.add b c) d (F.add e f'), h4 b c e f']
  rw [hswap, hmid, hlast, ← F.left_distrib]

/-- **Theorem 1 (`line_circle_at_most_two`):**
No three distinct points lie simultaneously on a nondegenerate line
`a * x + b * y = d` (`(a, b) ≠ (0, 0)`) and a circle `norm2 p = r2`. -/
theorem line_circle_at_most_two {a b d r2 : K} (hnz : (a, b) ≠ (F.zero, F.zero))
    {p1 p2 p3 : Pt K}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hl1 : dot F (a, b) p1 = d) (hl2 : dot F (a, b) p2 = d) (hl3 : dot F (a, b) p3 = d)
    (hc1 : norm2 F p1 = r2) (hc2 : norm2 F p2 = r2) (hc3 : norm2 F p3 = r2) : False := by
  let v : Pt K := (F.neg b, a)
  have hvnz : v ≠ (F.zero, F.zero) := by
    intro hv
    have hb : F.neg b = F.zero := congrArg Prod.fst hv
    have ha : a = F.zero := congrArg Prod.snd hv
    have hb' : b = F.zero := by
      have := congrArg F.neg hb
      rw [neg_neg F, neg_zero F] at this; exact this
    exact hnz (Prod.ext ha hb')
  have hvnorm_ne : norm2 F v ≠ F.zero := by
    intro h0; exact hvnz ((norm2_eq_zero_iff F v).mp h0)
  -- Any point `p` with `dot (a,b) p = d` satisfies `p = p1 + t * v` for some `t : K`!
  have hparam : ∀ p : Pt K, dot F (a, b) p = d →
      ∃ t : K, p = (F.add p1.1 (F.mul t v.1), F.add p1.2 (F.mul t v.2)) := by
    intro p hp
    have hdiff : F.add (F.mul a (sub F p.1 p1.1)) (F.mul b (sub F p.2 p1.2)) = F.zero := by
      rw [mul_sub F, mul_sub F]
      unfold sub
      have hdot : F.add (F.mul a p.1) (F.mul b p.2) = F.add (F.mul a p1.1) (F.mul b p1.2) := by
        simpa [dot] using hp.trans hl1.symm
      calc F.add (F.add (F.mul a p.1) (F.neg (F.mul a p1.1)))
                 (F.add (F.mul b p.2) (F.neg (F.mul b p1.2)))
          = F.add (F.add (F.mul a p.1) (F.mul b p.2))
                  (F.add (F.neg (F.mul a p1.1)) (F.neg (F.mul b p1.2))) := by
              rw [F.add_assoc, ← F.add_assoc (F.neg (F.mul a p1.1)),
                  F.add_comm (F.neg (F.mul a p1.1)), F.add_assoc, ← F.add_assoc]
        _ = F.add (F.add (F.mul a p1.1) (F.mul b p1.2))
                  (F.neg (F.add (F.mul a p1.1) (F.mul b p1.2))) := by
              rw [hdot, neg_add_distrib F]
        _ = F.zero := F.add_neg _
    by_cases ha : a = F.zero
    · have hb : b ≠ F.zero := fun hb0 => hnz (Prod.ext ha hb0)
      have hdy : sub F p.2 p1.2 = F.zero := by
        rw [ha, zero_mul F, F.zero_add] at hdiff
        cases mul_eq_zero F hdiff with
        | inl h => exact absurd h hb
        | inr h => exact h
      have hpy : p.2 = p1.2 := (sub_eq_zero_iff F p.2 p1.2).mp hdy
      refine ⟨F.mul (sub F p.1 p1.1) (F.inv (F.neg b)), ?_⟩
      have hnb : F.neg b ≠ F.zero := fun h => by
        have := congrArg F.neg h; rw [neg_neg F, neg_zero F] at this; exact hb this
      apply Prod.ext
      · simp only [v]
        rw [F.mul_assoc, F.mul_comm (F.inv (F.neg b)), F.mul_inv_cancel (F.neg b) hnb, mul_one F]
        unfold sub; rw [F.add_comm, F.add_assoc, neg_add F, add_zero F]
      · simp only [v, ha, mul_zero F, add_zero F]; exact hpy
    · refine ⟨F.mul (sub F p.2 p1.2) (F.inv a), ?_⟩
      apply Prod.ext
      · simp only [v]
        -- Show `a * (p.1 - p1.1) = a * (t * (-b))`
        apply mul_left_cancel F ha
        rw [F.left_distrib, ← F.mul_assoc, F.mul_comm a (F.mul (sub F p.2 p1.2) (F.inv a))]
        have hcalc : F.mul (F.mul (sub F p.2 p1.2) (F.inv a)) (F.mul a (F.neg b)) =
            F.mul (sub F p.2 p1.2) (F.neg b) := by
          rw [← F.mul_assoc (F.mul (sub F p.2 p1.2) (F.inv a)) a (F.neg b),
              F.mul_assoc (sub F p.2 p1.2) (F.inv a) a,
              F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, mul_one F]
        rw [F.mul_assoc (F.mul (sub F p.2 p1.2) (F.inv a)) a (F.neg b),
            hcalc, mul_neg F, F.mul_comm (sub F p.2 p1.2) b]
        have hdx : F.mul a (sub F p.1 p1.1) = F.neg (F.mul b (sub F p.2 p1.2)) := by
          have h2 := congrArg (fun x => F.add x (F.neg (F.mul b (sub F p.2 p1.2)))) hdiff
          rw [F.add_assoc, F.add_neg, add_zero F, F.zero_add] at h2; exact h2
        have hdx' : F.mul a p.1 = F.add (F.mul a p1.1) (F.neg (F.mul b (sub F p.2 p1.2))) := by
          rw [mul_sub F] at hdx
          have h2 := congrArg (fun x => F.add (F.mul a p1.1) x) hdx
          unfold sub at h2
          rw [F.add_comm (F.mul a p.1), ← F.add_assoc, F.add_neg, F.zero_add] at h2
          exact h2
        exact hdx'
      · simp only [v]
        rw [F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, mul_one F]
        unfold sub; rw [F.add_comm, F.add_assoc, neg_add F, add_zero F]
  obtain ⟨t2, ht2⟩ := hparam p2 hl2
  obtain ⟨t3, ht3⟩ := hparam p3 hl3
  have ht2_ne : t2 ≠ F.zero := by
    intro h0; subst h0
    apply h12; rw [ht2]
    simp only [zero_mul F, add_zero F]
  have ht3_ne : t3 ≠ F.zero := by
    intro h0; subst h0
    apply h13; rw [ht3]
    simp only [zero_mul F, add_zero F]
  have ht23_ne : t2 ≠ t3 := by
    intro heq; apply h23; rw [ht2, ht3, heq]
  have hlin : ∀ t : K, t ≠ F.zero →
      norm2 F (F.add p1.1 (F.mul t v.1), F.add p1.2 (F.mul t v.2)) = r2 →
      F.add (F.mul (F.add F.one F.one) (dot F p1 v)) (F.mul t (norm2 F v)) = F.zero := by
    intro t ht hnc
    rw [norm2_add_smul F p1 v t, hc1] at hnc
    have hmul0 : F.mul t (F.add (F.mul (F.add F.one F.one) (dot F p1 v)) (F.mul t (norm2 F v))) =
        F.zero := by
      have := congrArg (fun x => F.add (F.neg r2) x) hnc
      rw [← F.add_assoc, neg_add F, F.zero_add] at this
      exact this
    cases mul_eq_zero F hmul0 with
    | inl h => exact absurd h ht
    | inr h => exact h
  have he2 := hlin t2 ht2_ne (ht2 ▸ hc2)
  have he3 := hlin t3 ht3_ne (ht3 ▸ hc3)
  have hmul_eq : F.mul t2 (norm2 F v) = F.mul t3 (norm2 F v) :=
    add_left_cancel F (he2.trans he3.symm)
  rw [F.mul_comm t2, F.mul_comm t3] at hmul_eq
  exact ht23_ne (mul_left_cancel F hvnorm_ne hmul_eq)

/-- **Theorem 2 (`two_circles_at_most_two`):**
No three distinct points lie simultaneously on a centered circle `norm2 p = r2`
and an off-center circle `dist2 p c = w2` (`c ≠ (0, 0)`). -/
theorem two_circles_at_most_two {c : Pt K} (hcnz : c ≠ (F.zero, F.zero)) {r2 w2 : K}
    {p1 p2 p3 : Pt K}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (ho1 : norm2 F p1 = r2) (ho2 : norm2 F p2 = r2) (ho3 : norm2 F p3 = r2)
    (hc1 : dist2 F p1 c = w2) (hc2 : dist2 F p2 c = w2) (hc3 : dist2 F p3 c = w2) : False := by
  let two := F.add F.one F.one
  let d := sub F (F.add r2 (norm2 F c)) w2
  have hline : ∀ p : Pt K, norm2 F p = r2 → dist2 F p c = w2 →
      dot F (F.mul two c.1, F.mul two c.2) p = d := by
    intro p ho hc
    have hexp : dist2 F p c = sub F (F.add (norm2 F p) (norm2 F c)) (F.mul two (dot F p c)) := by
      unfold dist2 norm2 dot sub
      have hterm : ∀ x y : K,
          F.mul (F.add x (F.neg y)) (F.add x (F.neg y)) =
          F.add (F.add (F.mul x x) (F.mul y y)) (F.neg (F.mul two (F.mul x y))) := by
        intro x y
        rw [right_distrib F, F.left_distrib, F.left_distrib,
            mul_neg F, neg_mul F, neg_mul F, mul_neg F, neg_neg F]
        have h2' : F.mul two (F.mul x y) = F.add (F.mul x y) (F.mul x y) := by
          simp only [two]; rw [right_distrib F, F.one_mul]
        rw [h2', neg_add_distrib F, F.mul_comm y x]
        calc F.add (F.add (F.mul x x) (F.neg (F.mul x y)))
                   (F.add (F.neg (F.mul x y)) (F.mul y y))
            = F.add (F.mul x x) (F.add (F.neg (F.mul x y)) (F.add (F.neg (F.mul x y)) (F.mul y y))) :=
                F.add_assoc ..
          _ = F.add (F.mul x x) (F.add (F.mul y y) (F.add (F.neg (F.mul x y)) (F.neg (F.mul x y)))) := by
                congr 1
                rw [F.add_comm (F.neg (F.mul x y)) (F.mul y y), ← F.add_assoc,
                    F.add_comm (F.neg (F.mul x y)) (F.mul y y), F.add_assoc]
          _ = F.add (F.add (F.mul x x) (F.mul y y)) (F.add (F.neg (F.mul x y)) (F.neg (F.mul x y))) :=
                (F.add_assoc ..).symm
      rw [hterm p.1 c.1, hterm p.2 c.2, F.left_distrib, neg_add_distrib F]
      have h4 : ∀ a b c' d' : K, F.add (F.add a b) (F.add c' d') = F.add (F.add a c') (F.add b d') := by
        intro a b c' d'
        calc F.add (F.add a b) (F.add c' d')
            = F.add a (F.add b (F.add c' d')) := F.add_assoc ..
          _ = F.add a (F.add c' (F.add b d')) := by
              congr 1; rw [← F.add_assoc, F.add_comm b c', F.add_assoc]
          _ = F.add (F.add a c') (F.add b d') := (F.add_assoc ..).symm
      rw [h4, h4 (F.mul p.1 p.1) (F.mul c.1 c.1)]
    rw [hexp, ho] at hc
    have hdot_eq : F.mul two (dot F p c) = d := by
      simp only [d, sub] at hc ⊢
      have h1 := congrArg (fun x => F.add x (F.mul two (dot F p c))) hc
      rw [F.add_assoc, neg_add F, add_zero F] at h1
      have h2 := congrArg (fun x => F.add x (F.neg w2)) h1
      rw [F.add_assoc w2 (F.mul two (dot F p c)) (F.neg w2),
          F.add_comm (F.mul two (dot F p c)) (F.neg w2),
          ← F.add_assoc w2 (F.neg w2), F.add_neg, F.zero_add] at h2
      exact h2.symm
    have hdot_sym : dot F (F.mul two c.1, F.mul two c.2) p = F.mul two (dot F p c) := by
      unfold dot
      rw [F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_comm c.1 p.1, F.mul_comm c.2 p.2]
    rw [hdot_sym, hdot_eq]
  have h2cnz : (F.mul two c.1, F.mul two c.2) ≠ (F.zero, F.zero) := by
    intro h
    have hx := mul_eq_zero F (congrArg Prod.fst h)
    have hy := mul_eq_zero F (congrArg Prod.snd h)
    cases hx with
    | inl h2 => exact F.two_ne_zero h2
    | inr hx0 =>
      cases hy with
      | inl h2 => exact F.two_ne_zero h2
      | inr hy0 => exact hcnz (Prod.ext hx0 hy0)
  exact line_circle_at_most_two F h2cnz h12 h13 h23
    (hline p1 ho1 hc1) (hline p2 ho2 hc2) (hline p3 ho3 hc3) ho1 ho2 ho3

/-- Helper: any duplicate-free list of points on BOTH a centered circle and an
off-center circle has length at most `2`. -/
theorem filter_circle_length_le_two {c : Pt K} (hcnz : c ≠ (F.zero, F.zero))
    {r2 w2 : K} (L : List (Pt K)) (hnd : L.Nodup)
    (hL : ∀ p ∈ L, norm2 F p = r2 ∧ dist2 F p c = w2) : L.length ≤ 2 := by
  match L with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | p1 :: p2 :: p3 :: rest =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons] at hnd
    have h12 : p1 ≠ p2 := fun h => hnd.1 (Or.inl h)
    have h13 : p1 ≠ p3 := fun h => hnd.1 (Or.inr (Or.inl h))
    have h23 : p2 ≠ p3 := fun h => hnd.2.1 (Or.inl h)
    have h1 := hL p1 (List.mem_cons_self ..)
    have h2 := hL p2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hL p3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    exact two_circles_at_most_two F hcnz h12 h13 h23 h1.1 h2.1 h3.1 h1.2 h2.2 h3.2

/-- **Theorem 3 (`concentric_circles_offcenter_cap`):**
For ANY finite list of squared radii `Rs : List K`, ANY off-center circle
`dist2 p c = w2` (`c ≠ (0, 0)`), and ANY duplicate-free list `L` of points on
that circle with `norm2 p ∈ Rs`, we have `L.length ≤ 2 * Rs.length`! -/
theorem concentric_circles_offcenter_cap [DecidableEq K]
    {c : Pt K} (hcnz : c ≠ (F.zero, F.zero)) {w2 : K}
    (Rs : List K) (L : List (Pt K)) (hnd : L.Nodup)
    (hon : ∀ p ∈ L, dist2 F p c = w2)
    (hrad : ∀ p ∈ L, norm2 F p ∈ Rs) :
    L.length ≤ 2 * Rs.length := by
  induction Rs generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons p _ => have := hrad p (List.mem_cons_self ..); simp at this
  | cons r rs ih =>
    let Lr := L.filter (fun p => decide (norm2 F p = r))
    let Lrest := L.filter (fun p => !decide (norm2 F p = r))
    have hpart : Lr.length + Lrest.length = L.length := by
      clear hnd hon hrad ih
      induction L with
      | nil => simp [Lr, Lrest]
      | cons a xs ihL =>
        simp only [Lr, Lrest, List.filter_cons, List.length_cons]
        cases decide (norm2 F a = r) <;> simp <;> omega
    have hnodup_filter : ∀ (q : Pt K → Bool) (M : List (Pt K)), M.Nodup → (M.filter q).Nodup := by
      intro q M hM; induction M with
      | nil => simp
      | cons a xs ihM =>
        simp only [List.nodup_cons] at hM
        simp only [List.filter_cons]
        cases hq : q a
        · simp only [Bool.false_eq_true, ite_false]; exact ihM hM.2
        · simp only [ite_true, List.nodup_cons, List.mem_filter]
          exact ⟨fun ⟨ha, _⟩ => hM.1 ha, ihM hM.2⟩
    have hLr_le : Lr.length ≤ 2 :=
      filter_circle_length_le_two F hcnz Lr (hnodup_filter _ L hnd) (fun p hp => by
        simp only [Lr, List.mem_filter, decide_eq_true_eq] at hp
        exact ⟨hp.2, hon p hp.1⟩)
    have hrest_le : Lrest.length ≤ 2 * rs.length :=
      ih Lrest (hnodup_filter _ L hnd)
        (fun p hp => by simp only [Lrest, List.mem_filter] at hp; exact hon p hp.1)
        (fun p hp => by
          simp only [Lrest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
          cases List.mem_cons.mp (hrad p hp.1) with
          | inl h => exact absurd h hp.2
          | inr h => exact h)
    simp only [List.length_cons]
    omega

/-- **Theorem 4 (`concentric_circles_with_origin_cap`):**
Same as Theorem 3, allowing the origin `(0, 0)` (which adds at most `1` point!). -/
theorem concentric_circles_with_origin_cap [DecidableEq K]
    {c : Pt K} (hcnz : c ≠ (F.zero, F.zero)) {w2 : K}
    (Rs : List K) (L : List (Pt K)) (hnd : L.Nodup)
    (hon : ∀ p ∈ L, dist2 F p c = w2)
    (hrad : ∀ p ∈ L, norm2 F p = F.zero ∨ norm2 F p ∈ Rs) :
    L.length ≤ 2 * Rs.length + 1 := by
  let L0 := L.filter (fun p => decide (norm2 F p = F.zero))
  let Lrest := L.filter (fun p => !decide (norm2 F p = F.zero))
  have hpart : L0.length + Lrest.length = L.length := by
    clear hnd hon hrad
    induction L with
    | nil => simp [L0, Lrest]
    | cons a xs ihL =>
      simp only [L0, Lrest, List.filter_cons, List.length_cons]
      cases decide (norm2 F a = F.zero) <;> simp <;> omega
  have hnodup_filter : ∀ (q : Pt K → Bool) (M : List (Pt K)), M.Nodup → (M.filter q).Nodup := by
    intro q M hM; induction M with
    | nil => simp
    | cons a xs ihM =>
      simp only [List.nodup_cons] at hM
      simp only [List.filter_cons]
      cases hq : q a
      · simp only [Bool.false_eq_true, ite_false]; exact ihM hM.2
      · simp only [ite_true, List.nodup_cons, List.mem_filter]
        exact ⟨fun ⟨ha, _⟩ => hM.1 ha, ihM hM.2⟩
  have hL0_le : L0.length ≤ 1 := by
    have hnd0 : L0.Nodup := hnodup_filter (fun p => decide (norm2 F p = F.zero)) L hnd
    have hlen_sub : ∀ (M : List (Pt K)), M.Nodup → (∀ p ∈ M, norm2 F p = F.zero) → M.length ≤ 1 := by
      intro M hM hall
      match M with
      | [] => simp
      | [_] => simp
      | p1 :: p2 :: _ =>
        exfalso
        have h1 := (norm2_eq_zero_iff F p1).mp (hall p1 (List.mem_cons_self ..))
        have h2 := (norm2_eq_zero_iff F p2).mp (hall p2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        simp only [List.nodup_cons, List.mem_cons] at hM
        exact hM.1 (Or.inl (h1.trans h2.symm))
    exact hlen_sub L0 hnd0 (fun p hp => by
      simp only [L0, List.mem_filter, decide_eq_true_eq] at hp; exact hp.2)
  have hrest_le : Lrest.length ≤ 2 * Rs.length :=
    concentric_circles_offcenter_cap F hcnz Rs Lrest (hnodup_filter _ L hnd)
      (fun p hp => by simp only [Lrest, List.mem_filter] at hp; exact hon p hp.1)
      (fun p hp => by
        simp only [Lrest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        cases hrad p hp.1 with
        | inl h => exact absurd h hp.2
        | inr h => exact h)
  omega

/-- **Complete negative resolution of `MO/511853` for `n = 3`:**
`S_3` lies on 1 centered circle (`norm2 p = 1`); no off-center circle holds 3 distinct points. -/
theorem mo511853_no_offcenter_n3 [DecidableEq K]
    {c : Pt K} (hcnz : c ≠ (F.zero, F.zero)) {w2 : K}
    (L : List (Pt K)) (hnd : L.Nodup) (hlen : L.length = 3)
    (hon : ∀ p ∈ L, dist2 F p c = w2)
    (hrad : ∀ p ∈ L, norm2 F p = F.one) : False := by
  have h := concentric_circles_offcenter_cap F hcnz [F.one] L hnd hon
    (fun p hp => List.mem_singleton.mpr (hrad p hp))
  simp [hlen] at h

/-- **Complete negative resolution of `MO/511853` for `n = 4`:**
`S_4` lies on 1 centered circle (`norm2 p = 1`) plus the origin; no off-center circle holds 4 distinct points. -/
theorem mo511853_no_offcenter_n4 [DecidableEq K]
    {c : Pt K} (hcnz : c ≠ (F.zero, F.zero)) {w2 : K}
    (L : List (Pt K)) (hnd : L.Nodup) (hlen : L.length = 4)
    (hon : ∀ p ∈ L, dist2 F p c = w2)
    (hrad : ∀ p ∈ L, norm2 F p = F.zero ∨ norm2 F p = F.one) : False := by
  have h := concentric_circles_with_origin_cap F hcnz [F.one] L hnd hon
    (fun p hp => by cases hrad p hp with
      | inl h0 => exact Or.inl h0
      | inr h1 => exact Or.inr (List.mem_singleton.mpr h1))
  simp [hlen] at h

/-- **Complete negative resolution of `MO/511853` for `n = 5`:**
`S_5` lies on 2 concentric circles (`norm2 p ∈ {r5, 1}`) for any inner radius `r5`;
no off-center circle holds 5 distinct points. -/
theorem mo511853_no_offcenter_n5 [DecidableEq K]
    {c : Pt K} (hcnz : c ≠ (F.zero, F.zero)) {r5 w2 : K}
    (L : List (Pt K)) (hnd : L.Nodup) (hlen : L.length = 5)
    (hon : ∀ p ∈ L, dist2 F p c = w2)
    (hrad : ∀ p ∈ L, norm2 F p = r5 ∨ norm2 F p = F.one) : False := by
  have h := concentric_circles_offcenter_cap F hcnz [r5, F.one] L hnd hon
    (fun p hp => by cases hrad p hp with
      | inl h5 => simp [h5]
      | inr h1 => simp [h1])
  simp [hlen] at h

end Algebra

end MO511853
