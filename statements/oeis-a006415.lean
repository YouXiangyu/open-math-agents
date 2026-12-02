import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Basic

/-!
OEIS A006415. Oriented, rooted toroidal maps with a distinguished spanning tree.
Source: https://oeis.org/A006415. The count below uses labelled darts and the
Walsh–Lehman topological vertex-split convention. The root is dart zero.
-/

namespace OMA.S_oeis_a006415

abbrev Dart (n : ℕ) := Fin (2 * (n + 3))

noncomputable def cycles {n : ℕ} (r : Equiv.Perm (Dart n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => ∀ j : ℕ, x ≤ (r ^ j) x).card

def connected {n : ℕ} (r a : Equiv.Perm (Dart n)) (edges : Finset (Dart n)) : Prop :=
  ∀ x y : Dart n, Relation.ReflTransGen
    (fun u v => r u = v ∨ (u ∈ edges ∧ a u = v)) x y

structure MapData (n : ℕ) where
  rotation : Equiv.Perm (Dart n)
  partner : Equiv.Perm (Dart n)
  tree : Finset (Dart n)

def MapData.Valid {n : ℕ} (d : MapData n) : Prop :=
  let r := d.rotation
  let a := d.partner
  a * a = 1 ∧ (∀ x, a x ≠ x) ∧ cycles r = n + 1 ∧ cycles (r * a) = 2 ∧
  connected r a Finset.univ ∧
  (∀ x y, x ≠ y → (∃ j : ℕ, (r ^ j) x = y) →
    connected (r * Equiv.swap x y) a Finset.univ) ∧
  (∀ x, x ∈ d.tree ↔ a x ∈ d.tree) ∧ d.tree.card = 2 * n ∧ connected r a d.tree

/-- Dart 0 is the root. The remaining labels may be permuted freely. -/
noncomputable def mapCount (n : ℕ) : ℕ :=
  Nat.card {d : MapData n // d.Valid} / (2 * (n + 3) - 1).factorial

def irvine (n : ℕ) : ℕ :=
  4 * (n + 4).choose 4 + 84 * (n + 4).choose 5 + 456 * (n + 4).choose 6 +
  996 * (n + 4).choose 7 + 950 * (n + 4).choose 8 + 330 * (n + 4).choose 9

/-- The full question uses the map count, independently of the proposed formula. -/
def IrvineConjecture : Prop := ∀ n, mapCount n = irvine n

theorem main : ∀ n : ℕ, mapCount n = irvine n := by
  sorry

end OMA.S_oeis_a006415
