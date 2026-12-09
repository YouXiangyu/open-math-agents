import OMAReductions.R_mo_506803_R1

/-!
A second route for the remaining Nakao quartic problem, using full two-descent.
The fibre is a two-covering of Y² = X(X+A)(X+B).

H1 is the open arithmetic choice of a slope. It has a conditional approach via
simultaneous prime values. No prime-values conjecture is asserted here.
For instance the candidate for n = 1019 is a = -41, b = 12.

H2 is the split-cubic form of the small Selmer result in Colliot-Thélène and
Skorobogatov, arXiv:2612.02859, Corollary 1.3(ii). Its formal proof is owed.
A real point and primitive solutions at every prime power express solubility
over every completion, by compactness. The two integer coefficients represent
rational square classes. For nonzero integers, the quotient is a rational
square iff their product is an integer square. Thus small means at most eight
classes. Counting classes, including those corresponding to torsion, bounds
the dimension by three. A positive rank by itself would give no such bound.

The proof below gives the integral reconstruction, including nonvanishing.
-/

namespace OMA.R_mo_506803_R1_H3_R2

/-- Choose a fibre with a locally soluble target and at most eight Selmer classes. -/
def H1 : Prop :=
  let localPair := fun A B c d : ℤ =>
    c ≠ 0 ∧ d ≠ 0 ∧
    (∃ x y w z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
      (c:ℝ)*x^2 + A*z^2 = d*y^2 ∧ (c:ℝ)*x^2 + B*z^2 = (c:ℝ)*d*w^2) ∧
    ∀ p : ℕ, Nat.Prime p → ∀ j : ℕ, ∃ x y w z : ℤ,
      (¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ w ∧ (p:ℤ) ∣ z)) ∧
      (p:ℤ)^j ∣ c*x^2 + A*z^2 - d*y^2 ∧
      (p:ℤ)^j ∣ c*x^2 + B*z^2 - c*d*w^2
  let small := fun A B : ℤ =>
    ∀ f : Fin 9 → ℤ × ℤ, (∀ i, localPair A B (f i).1 (f i).2) →
      ∃ i j, i ≠ j ∧ IsSquare ((f i).1 * (f j).1) ∧ IsSquare ((f i).2 * (f j).2)
  ∀ n : ℕ, Squarefree n → Nat.Coprime n 290 → 1000 < n →
    (¬ ∃ i j : ℤ, (n:ℤ) = 3*i^2+j^2) →
    ∃ a b : ℤ,
    let U := a*(a+b)
    let V := b*(a-b)
    let H := a^2-2*a*b-b^2
    let A := (n:ℤ)*U*(a^2-2*a*b+3*b^2)
    let B := (n:ℤ)*V*(3*a^2+2*a*b+b^2)
    A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧
      localPair A B (-U*V) ((n:ℤ)*U*H) ∧ small A B

/-- Low Selmer rank local-global principle for a split cubic, in elementary coordinates. -/
def H2 : Prop :=
  let localPair := fun A B c d : ℤ =>
    c ≠ 0 ∧ d ≠ 0 ∧
    (∃ x y w z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
      (c:ℝ)*x^2 + A*z^2 = d*y^2 ∧ (c:ℝ)*x^2 + B*z^2 = (c:ℝ)*d*w^2) ∧
    ∀ p : ℕ, Nat.Prime p → ∀ j : ℕ, ∃ x y w z : ℤ,
      (¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ w ∧ (p:ℤ) ∣ z)) ∧
      (p:ℤ)^j ∣ c*x^2 + A*z^2 - d*y^2 ∧
      (p:ℤ)^j ∣ c*x^2 + B*z^2 - c*d*w^2
  let small := fun A B : ℤ =>
    ∀ f : Fin 9 → ℤ × ℤ, (∀ i, localPair A B (f i).1 (f i).2) →
      ∃ i j, i ≠ j ∧ IsSquare ((f i).1 * (f j).1) ∧ IsSquare ((f i).2 * (f j).2)
  ∀ A B c d : ℤ, A ≠ 0 → B ≠ 0 → A ≠ B → localPair A B c d → small A B →
    ∃ x y w z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
      c*x^2 + A*z^2 = d*y^2 ∧ c*x^2 + B*z^2 = c*d*w^2

theorem main : H1 → H2 → OMA.R_mo_506803_R1.H3 := by
  intro hfibre hglobal n hsq hc hn hform
  obtain ⟨a,b,ha,hb,hdiff,hloc,hsmall⟩ := hfibre n hsq hc hn hform
  let U := a*(a+b)
  let V := b*(a-b)
  let H := a^2-2*a*b-b^2
  let K := a^2-2*a*b+3*b^2
  let G := 3*a^2+2*a*b+b^2
  let N := (n:ℤ)
  have hN : N ≠ 0 := by unfold N; omega
  have hu : U ≠ 0 := by
    change N*U*K ≠ 0 at ha
    intro he
    apply ha
    rw [he]; ring
  have hv : V ≠ 0 := by
    change N*V*G ≠ 0 at hb
    intro he
    apply hb
    rw [he]; ring
  have hh : H ≠ 0 := by
    change N*U*K ≠ N*V*G at hdiff
    have e : N*U*K-N*V*G=N*H^2 := by unfold U K V G H; ring
    intro he
    rw [he] at e
    apply hdiff
    linarith
  obtain ⟨r,v,t,z,h0,ev,et⟩ :=
    hglobal (N*U*K) (N*V*G) (-U*V) (N*U*H) ha hb hdiff hloc hsmall
  have eu : N*H*(U*t)^2 = U*r^2 - N*G*z^2 := by
    apply mul_left_cancel₀ hv
    linear_combination et
  have ew : N*H*v^2 = N*K*z^2 - V*r^2 := by
    apply mul_left_cancel₀ hu
    linear_combination -ev
  have ident : (U*r^2-N*G*z^2)^2 +
      6*(U*r^2-N*G*z^2)*(N*K*z^2-V*r^2) + (N*K*z^2-V*r^2)^2 +
      8*(N*H)^2*z^4 = H^2*r^4 := by
    unfold U V G K H
    ring
  rw [← eu, ← ew] at ident
  have quartic : (N*(U*t+v))^4 + (N*(U*t-v))^4 + (2*N*z)^4 = 2*N^2*r^4 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh)
    linear_combination 2*N^2*ident
  refine ⟨_,_,_,r,?_,quartic⟩
  intro hr
  rw [hr] at quartic
  have pa : 0 ≤ (N*(U*t+v))^4 := by positivity
  have pb : 0 ≤ (N*(U*t-v))^4 := by positivity
  have pc : 0 ≤ (2*N*z)^4 := by positivity
  have h1 : (N*(U*t+v))^4=0 := by linarith only [quartic,pa,pb,pc]
  have h2 : (N*(U*t-v))^4=0 := by linarith only [quartic,pa,pb,pc]
  have h3 : (2*N*z)^4=0 := by linarith only [quartic,pa,pb,pc]
  have e1 := (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h1)).resolve_left hN
  have e2 := (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h2)).resolve_left hN
  have e3 := (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h3)).resolve_left (mul_ne_zero (by decide) hN)
  have et0 : t = 0 := (mul_eq_zero.mp (show U*t=0 by omega)).resolve_left hu
  omega

end OMA.R_mo_506803_R1_H3_R2
