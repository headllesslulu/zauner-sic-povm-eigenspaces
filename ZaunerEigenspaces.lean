import Init

/-!
Arithmetic and linear-algebraic parts of "The specified eigenspaces in
Zauner's conjecture".  The formulas below for shifts are twice the
exponents measured in units of π/√3.  No analysis or quantum dilogarithm
identities are assumed as axioms in this file.  Those parts of the
argument are provided in the accompanying paper.
-/

namespace ZaunerEigenspaces
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem sector (d a b c : Int) (hd : 0 < d)
    (ha : 0 ≤ a ∧ a < d) (hb : 0 ≤ b ∧ b < d) (hc : 0 ≤ c ∧ c < d)
    (hk : ∃ k : Int, a+b+c = k*d) (hn : a+b+c ≠ 0) :
    a+b+c = d ∨
    (a+b+c = 2*d ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ (d-a)+(d-b)+(d-c) = d) := by
  obtain ⟨k,hk⟩ := hk
  have kpos : 1 ≤ k := by
    by_cases h : k ≤ 0
    · have q := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ d by omega)
      rw [Int.zero_mul] at q
      omega
    · omega
  have kt : k < 3 := by
    by_cases h : 3 ≤ k
    · have q := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ d by omega)
      omega
    · omega
  have kcases : k = 1 ∨ k = 2 := by omega
  rcases kcases with h | h
  · subst k
    omega
  · subst k
    omega

theorem fixedByThirdStep {X : Type} (cycle : X → X)
    (cubed : ∀ x, cycle (cycle (cycle x)) = x) (x : X) :
    cycle (cycle (cycle (cycle (cycle (cycle x))))) = x := by
  rw [cubed, cubed]

theorem twoBounds (t : Int) : t ≤ t*t ∧ -t ≤ t*t := by
  by_cases h : 1 ≤ t
  · have k := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ t by omega)
    rw [Int.one_mul] at k
    omega
  · by_cases g : t ≤ -1
    · have k := Int.mul_le_mul_of_nonneg_right (show 1 ≤ -t by omega) (show 0 ≤ -t by omega)
      rw [Int.one_mul, Int.neg_mul_neg] at k
      omega
    · have k : t = 0 := by omega
      subst t
      decide

/-- Relabel coordinates so that the first realizes the maximum absolute value. -/
theorem shellSquares (r x y z : Int) (hr : 1 ≤ r) (hs : x+y+z = 0)
    (hx : x = r ∨ x = -r) :
    2*r ≤ x*x+y*y+z*z ∧ (2 ≤ r → 3*r ≤ x*x+y*y+z*z) := by
  have hy := twoBounds y
  have hz := twoBounds z
  have hxx := twoBounds x
  constructor
  · omega
  · intro h
    have v := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ r by omega)
    rcases hx with eq | eq
    · subst x
      omega
    · subst x
      rw [Int.neg_mul_neg]
      omega

theorem lowerDot (r a b c x y z : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : -r ≤ x) (hy : -r ≤ y) (hz : -r ≤ z) :
    -((a+b+c)*r) ≤ a*x+b*y+c*z := by
  have u := Int.mul_le_mul_of_nonneg_left hx ha
  have v := Int.mul_le_mul_of_nonneg_left hy hb
  have w := Int.mul_le_mul_of_nonneg_left hz hc
  rw [Int.mul_neg] at u v w
  simp only [Int.add_mul]
  omega

/-- Large shells about any point of the closed triangle. -/
theorem directTail (d r a b c x y z : Int) (hd : 4 ≤ d) (hr : 2 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = d)
    (hx : -r ≤ x) (hy : -r ≤ y) (hz : -r ≤ z)
    (hmax : x = r ∨ x = -r) (hzero : x+y+z = 0) :
    4*r ≤ d*(x*x+y*y+z*z)+2*(a*x+b*y+c*z) := by
  have low := lowerDot r a b c x y z ha hb hc hx hy hz
  rw [hs] at low
  have sum := (shellSquares r x y z (by omega) hzero hmax).2 hr
  have step := Int.mul_le_mul_of_nonneg_left sum (show 0 ≤ d by omega)
  have bound := Int.mul_le_mul_of_nonneg_right hd (show 0 ≤ r by omega)
  rw [Int.mul_left_comm d 3] at step
  omega

/-- Every nontrivial shell over a strictly positive triple has extra decay. -/
theorem directInterior (d r a b c x y z : Int) (hd : 4 ≤ d) (hr : 1 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hs : a+b+c = d)
    (hx : -r ≤ x) (hy : -r ≤ y) (hz : -r ≤ z)
    (hmax : x = r ∨ x = -r) (hzero : x+y+z = 0) :
    6*r ≤ d*(x*x+y*y+z*z)+2*(a*x+b*y+c*z) := by
  have low := lowerDot r (a-1) (b-1) (c-1) x y z (by omega) (by omega) (by omega) hx hy hz
  rw [show a-1+(b-1)+(c-1) = d-3 by omega] at low
  simp only [Int.sub_mul, Int.one_mul] at low
  have sum := (shellSquares r x y z hr hzero hmax).1
  have step := Int.mul_le_mul_of_nonneg_left sum (show 0 ≤ d by omega)
  rw [Int.mul_left_comm d 2] at step
  omega

/-- For reflected lifts choose a first coordinate equal to the largest coordinate. -/
theorem reflectedTail (d r a b c y z : Int) (hd : 4 ≤ d) (hr : 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hs : a+b+c = d)
    (hy : y ≤ r) (hz : z ≤ r) (ht : r+y+z = 2) :
    2*(3*r-2) ≤ d*(r*r+y*y+z*z)-2*(a*r+b*y+c*z) := by
  have vy := Int.mul_le_mul_of_nonneg_left hy (show 0 ≤ b-1 by omega)
  have vz := Int.mul_le_mul_of_nonneg_left hz (show 0 ≤ c-1 by omega)
  simp only [Int.sub_mul,Int.one_mul] at vy vz
  have p := Int.mul_le_mul_of_nonneg_right hr (show 0 ≤ r by omega)
  have sy := twoBounds y
  have sz := twoBounds z
  have e := Int.mul_le_mul_of_nonneg_left
    (show 2*r ≤ r*r+y*y+z*z by omega) (show 0 ≤ d by omega)
  rw [Int.mul_left_comm d 2] at e
  have eq : d*r = a*r+b*r+c*r := by
    rw [← hs, Int.add_mul, Int.add_mul]
  omega

theorem reflectedCount (r y z : Int) (hy : y ≤ r) (hz : z ≤ r)
    (ht : r+y+z = 2) : 2-2*r ≤ y ∧ y ≤ r ∧ r-(2-2*r)+1 = 3*r-1 := by omega

/-- The three upper bounds after summing geometric series, with denominators cleared. -/
theorem seriesBounds :
    (3 * (3*125*25*24^2 + 3*25*24^2 + 6*49*625) < 2*625*25*24^2) ∧
    (10*6*125 < 124^2) ∧
    (3 * (3*25*124^2 + 9*25*249) < 2*125*124^2) := by decide

/-- Select the exact eigenvalue without requiring a normalized vector.
Here U is the unitary, B the rank-one map, and L an invariant functional. -/
theorem selectLine {V K : Type} (zero : V) (o : K) (mul : K → V → V)
    (U B : V → V) (L : V → K)
    (span : ∀ x y, B x ≠ zero → ∃ c, B y = mul c (B x))
    (hom : ∀ c v, U (mul c v) = mul c (U v))
    (stable : ∀ x, ∃ y, U (B x) = B y)
    (detected : ∀ c v, L v ≠ o → L (mul c v) = L v → mul c v = v)
    (hz : L zero = o) (hinv : ∀ v, L (U v) = L v)
    (x : V) (h : L (B x) ≠ o) : ∀ y, U (B y) = B y := by
  have nz : B x ≠ zero := by
    intro eq
    rw [eq, hz] at h
    exact h rfl
  obtain ⟨w,hw⟩ := stable x
  obtain ⟨c,hc⟩ := span x w nz
  have fix : U (B x) = B x := by
    have hv := hinv (B x)
    rw [hw,hc] at hv
    exact (hw.trans hc).trans (detected c _ h hv)
  intro y
  obtain ⟨k,hk⟩ := span x y nz
  rw [hk,hom,fix]

#check sector
#check directTail
#check directInterior
#check reflectedTail
#check seriesBounds
#check selectLine
end ZaunerEigenspaces
