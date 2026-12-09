import OMAReductions.R_mo_506803_R1

/-!
For the open branch of Nakao's quartic, H1 constructs a two-parameter
family of square classes. At r = 1 its weight is 4(3 + 32t² + 108t⁴).
For example t = 4 gives n = 28163 and d = 2, beyond 1000 and outside
3p² + q² by reduction modulo 3. Varying t produces unbounded examples:
take t divisible by 290 and by all primes up to a given bound other than
3, with 3 not dividing t. The parenthesized weight is then 2 modulo 3
and is prime to all the other small primes. Its squarefree part has the
same residue modulo 3 and exceeds the bound.

H2 asks for an integral point on a pair of quadrics in the remaining
square classes. The reverse direction of pencil_iff proves that passing
to a rational slope loses no solutions, including the exceptional slope.
This is a reduction. Global existence in H2 remains open.
-/

namespace OMA.R_mo_506803_R1_H3_R1

lemma diagonal_identity (r s x z : ℤ) :
    (r^2 - 2*s^2)^2 * (x^4 + z^4) +
    ((-r^2 + 4*r*s - 2*s^2)*(x^2+z^2) - 2*(r^2 - 2*r*s + 2*s^2)*x*z)^2 =
    2 * ((r^2 - 2*r*s + 2*s^2)*(x^2+z^2) - (-r^2 + 4*r*s - 2*s^2)*x*z)^2 := by
  ring

lemma reconstruct {r s x y z w : ℤ} (hn : r^2 - 2*s^2 ≠ 0)
    (hy : (r^2 - 2*s^2)*y^2 =
      (-r^2 + 4*r*s - 2*s^2)*(x^2+z^2) - 2*(r^2 - 2*r*s + 2*s^2)*x*z)
    (hw : (r^2 - 2*s^2)*w =
      (r^2 - 2*r*s + 2*s^2)*(x^2+z^2) - (-r^2 + 4*r*s - 2*s^2)*x*z) :
    x^4 + y^4 + z^4 = 2*w^2 := by
  have h := diagonal_identity r s x z
  rw [← hy, ← hw] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination h

private lemma parametrize {a b h : ℤ} (hh : h ≠ 0) (he : 2*b^2-a^2=h^2) :
    ∃ r s : ℤ, r^2-2*s^2 ≠ 0 ∧
      (-r^2+4*r*s-2*s^2)*h = (r^2-2*s^2)*a ∧
      (r^2-2*r*s+2*s^2)*h = (r^2-2*s^2)*b := by
  by_cases hs : a+2*b-h=0
  · have hab : 2*(a+b)^2 = 0 := by
      linear_combination -he + (a+2*b+h)*hs
    have hab' : a+b = 0 := by nlinarith
    refine ⟨1, 0, by decide, ?_, ?_⟩ <;> linarith
  · refine ⟨2*(a+b), a+2*b-h, ?_, ?_, ?_⟩
    · have id : (2*(a+b))^2-2*(a+2*b-h)^2=4*h*(a+2*b-h) := by
        linear_combination -2*he
      rw [id]
      exact mul_ne_zero (mul_ne_zero (by decide) hh) hs
    · linear_combination 2*(h+a)*he
    · linear_combination 2*(b-h)*he

lemma extract {x y z w : ℤ} (hne : x^4+z^4 ≠ 0)
    (he : x^4 + y^4 + z^4 = 2*w^2) :
    ∃ r s : ℤ, r^2-2*s^2 ≠ 0 ∧
    (r^2-2*s^2)*y^2 = (-r^2+4*r*s-2*s^2)*(x^2+z^2)-2*(r^2-2*r*s+2*s^2)*x*z ∧
    (r^2-2*s^2)*w = (r^2-2*r*s+2*s^2)*(x^2+z^2)-(-r^2+4*r*s-2*s^2)*x*z := by
  let a := (x^2+z^2)*y^2+2*x*z*w
  let b := x*z*y^2+(x^2+z^2)*w
  have norm : 2*b^2-a^2=(x^4+z^4)^2 := by
    dsimp [a, b]
    linear_combination -(x^4+z^4)*he
  obtain ⟨r,s,h0,ha,hb⟩ := parametrize hne norm
  refine ⟨r,s,h0,?_,?_⟩
  · apply mul_left_cancel₀ hne
    dsimp [a,b] at ha hb
    linear_combination -(x^2+z^2)*ha + 2*x*z*hb
  · apply mul_left_cancel₀ hne
    dsimp [a,b] at ha hb
    linear_combination x*z*ha - (x^2+z^2)*hb

/-- A reversible integral model: a pair of quadrics over a rational slope.
The sign on the mixed term of the second quadric is essential. -/
lemma pencil_iff (n : ℕ) (hn : 0 < n) :
    (∃ A B C D : ℤ, D ≠ 0 ∧ A^4+B^4+C^4=2*(n:ℤ)^2*D^4) ↔
    ∃ r s x y z d : ℤ, d ≠ 0 ∧ r^2-2*s^2 ≠ 0 ∧
      (r^2-2*s^2)*y^2 = (-r^2+4*r*s-2*s^2)*(x^2+z^2)-2*(r^2-2*r*s+2*s^2)*x*z ∧
      (r^2-2*s^2)*((n:ℤ)*d^2) = (r^2-2*r*s+2*s^2)*(x^2+z^2)-(-r^2+4*r*s-2*s^2)*x*z := by
  constructor
  · rintro ⟨X,Y,Z,d,hd,eq⟩
    have eq' : X^4+Y^4+Z^4=2*((n:ℤ)*d^2)^2 := by rw [eq]; ring
    obtain ⟨x,y,z,hnz,he⟩ : ∃ x y z : ℤ, x^4+z^4 ≠ 0 ∧
        x^4+y^4+z^4=2*((n:ℤ)*d^2)^2 := by
      by_cases h : X^4+Z^4 = 0
      · refine ⟨Y,X,Z,?_,by rw [add_comm (Y^4)]; exact eq'⟩
        intro hz
        have hp : 0 < 2*((n:ℤ)*d^2)^2 := by positivity
        have hZ : 0 ≤ Z^4 := by positivity
        linarith
      · exact ⟨X,Y,Z,h,eq'⟩
    obtain ⟨r,s,hnz',h1,h2⟩ := extract hnz he
    exact ⟨r,s,x,y,z,d,hd,hnz',h1,h2⟩
  · rintro ⟨r,s,x,y,z,d,hd,hnz,h1,h2⟩
    exact ⟨x,y,z,d,hd,(reconstruct hnz h1 h2).trans (by ring)⟩

/-- A two-parameter family. The coefficient is the squarefree part
of W whenever W is positive and n is squarefree. -/
def H1 : Prop :=
  let W := fun r t : ℤ =>
    let q := r^2+r+1
    let u := q*(r+1)^2
    let v := r^4+1
    let j := 3*r^4+8*r^3+12*r^2+8*r+3
    let e := 2*r^4-r^3-r+2
    q*(u*t^2-v)^2 + j*t*((r+1)^2*e*t-(r^2-1)*(u*t^2+v))
  ∀ (n : ℕ) (r t d : ℤ), d ≠ 0 → W r t = (n:ℤ)*d^2 →
    ∃ A B C D : ℤ, D ≠ 0 ∧ A^4+B^4+C^4=2*(n:ℤ)^2*D^4

/-- Residual obligation: find a common integral point on two quadrics
for the square classes left over after the constructed family. -/
def H2 : Prop :=
  let W := fun r t : ℤ =>
    let q := r^2+r+1
    let u := q*(r+1)^2
    let v := r^4+1
    let j := 3*r^4+8*r^3+12*r^2+8*r+3
    let e := 2*r^4-r^3-r+2
    q*(u*t^2-v)^2 + j*t*((r+1)^2*e*t-(r^2-1)*(u*t^2+v))
  ∀ n : ℕ, Squarefree n → Nat.Coprime n 290 → 1000 < n →
    (¬ ∃ p q : ℤ, (n:ℤ) = 3*p^2+q^2) →
    (¬ ∃ r t d : ℤ, d ≠ 0 ∧ W r t = (n:ℤ)*d^2) →
    ∃ r s x y z d : ℤ, d ≠ 0 ∧ r^2-2*s^2 ≠ 0 ∧
      (r^2-2*s^2)*y^2 = (-r^2+4*r*s-2*s^2)*(x^2+z^2)-2*(r^2-2*r*s+2*s^2)*x*z ∧
      (r^2-2*s^2)*((n:ℤ)*d^2) = (r^2-2*r*s+2*s^2)*(x^2+z^2)-(-r^2+4*r*s-2*s^2)*x*z

theorem main : H1 → H2 → OMA.R_mo_506803_R1.H3 := by
  intro family residual n hsq hc hbig hform
  let W := fun r t : ℤ =>
    let q := r^2+r+1
    let u := q*(r+1)^2
    let v := r^4+1
    let j := 3*r^4+8*r^3+12*r^2+8*r+3
    let e := 2*r^4-r^3-r+2
    q*(u*t^2-v)^2 + j*t*((r+1)^2*e*t-(r^2-1)*(u*t^2+v))
  by_cases h : ∃ r t d : ℤ, d ≠ 0 ∧ W r t = (n:ℤ)*d^2
  · obtain ⟨r,t,d,hd,hw⟩ := h
    exact family n r t d hd hw
  · exact (pencil_iff n (by omega)).mpr (residual n hsq hc hbig hform h)

end OMA.R_mo_506803_R1_H3_R1
