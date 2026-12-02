import OMAStatements.S_oeis_a006415
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Hom.Set
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-! A006415: six endpoint chord enumeration, for every size. The proof uses the
independent dart-count definitions in the proposed statement. Modular source:
https://github.com/YouXiangyu/ai-for-math/tree/main/problems/oeis-a006415/chords -/

-- MapCount.lean
namespace OMA.S_oeis_a006415

private theorem choose_step (n k : ℕ) :
    ((n : ℤ) + 5) * ((n + 4).choose k : ℤ) =
      (((n + 4).choose k : ℤ) + (n + 4).choose (k + 1)) * (k + 1 : ℤ) := by
  have h := Nat.add_one_mul_choose_eq (n + 4) k
  rw [Nat.choose_succ_succ'] at h
  exact_mod_cast h

/-- The four computed orbit weights give precisely Irvine's six coefficients.
The factor 3 clears both denominators in the kernel table. -/
theorem census_identity (n : ℕ) :
    2 * ((n : ℤ) + 3) *
      (2 * ((n + 5).choose 5 : ℤ) + 27 * (n + 5).choose 6 +
       75 * (n + 5).choose 7 + 55 * (n + 5).choose 8) = 3 * (irvine n : ℤ) := by
  let b (i : ℕ) : ℤ := (n + 4).choose i
  change 2 * ((n : ℤ) + 3) *
    (2 * ((n + 5).choose 5 : ℤ) + 27 * (n + 5).choose 6 +
     75 * (n + 5).choose 7 + 55 * (n + 5).choose 8) = _
  have pascal (k : ℕ) : ((n + 5).choose (k + 1) : ℤ) = b k + b (k + 1) := by
    dsimp only [b]
    exact_mod_cast Nat.choose_succ_succ' (n + 4) k
  rw [show ((n + 5).choose 5 : ℤ) = _ from pascal 4,
      show ((n + 5).choose 6 : ℤ) = _ from pascal 5,
      show ((n + 5).choose 7 : ℤ) = _ from pascal 6,
      show ((n + 5).choose 8 : ℤ) = _ from pascal 7]
  unfold irvine
  push_cast
  dsimp only [b]
  linear_combination 4 * choose_step n 4 + 58 * choose_step n 5 +
    204 * choose_step n 6 + 260 * choose_step n 7 + 110 * choose_step n 8

end OMA.S_oeis_a006415

-- Audit.lean
/-! An exact closed-cut test for the vertex-splitting condition of MapData.Valid. -/
namespace OMA.S_oeis_a006415.Audit
open Equiv

variable {α : Type*}
def Closed (p : Perm α) (S : α → Prop) : Prop := ∀ z, S (p z) ↔ S z

theorem perm_closed [Finite α] (p : Perm α) (S : α → Prop)
    (h : ∀ z, S z → S (p z)) : Closed p S := by
  have hpow (i : ℕ) (w : α) : S w → S ((p^i) w) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (h _).comp ih
  intro z
  obtain ⟨i, hi⟩ := (Perm.SameCycle.rfl (f:=p) (x:=z)).apply_left.exists_nat_pow_eq
  exact ⟨fun hs => hi ▸ hpow i (p z) hs, h z⟩

theorem not_connected_iff {n : ℕ} (r a : Perm (Dart n)) :
    ¬ connected r a Finset.univ ↔
      ∃ S : Dart n → Prop, (∃ x, S x) ∧ (∃ y, ¬S y) ∧ Closed r S ∧ Closed a S := by
  classical
  constructor
  · intro hn
    unfold connected at hn
    push Not at hn
    obtain ⟨x,y,hn⟩ := hn
    let S : Dart n → Prop := fun z => Relation.ReflTransGen
      (fun u v => r u = v ∨ (u ∈ (Finset.univ : Finset (Dart n)) ∧ a u = v)) x z
    exact ⟨S, ⟨x,.refl⟩, ⟨y,hn⟩, perm_closed r S (fun _ h => h.tail (.inl rfl)),
      perm_closed a S (fun z h => h.tail (.inr ⟨Finset.mem_univ z,rfl⟩))⟩
  · rintro ⟨S,⟨x,hx⟩,⟨y,hy⟩,hr,ha⟩ hall
    apply hy
    clear hy
    have path := hall x y
    induction path with
    | refl => exact hx
    | tail _ step ih =>
      rcases step with eq | ⟨_,eq⟩
      · exact eq ▸ (hr _).2 ih
      · exact eq ▸ (ha _).2 ih

/-- A set whose membership changes at precisely one entrance and one exit.
For a one-cycle permutation this is an ordinary proper nonempty cyclic interval. -/
def Arc (c : Perm α) (S : α → Prop) : Prop :=
  ∃ u v, ¬ S u ∧ S v ∧ S (c u) ∧ ¬ S (c v) ∧
    ∀ z, z ≠ u → z ≠ v → (S (c z) ↔ S z)

theorem sameCycle_of_arc [Finite α] (r : Perm α) (S : α → Prop) (u v : α)
    (hu : ¬ S u) (hv : S v) (hru : S (r u))
    (hrest : ∀ z, z ≠ u → z ≠ v → (S (r z) ↔ S z)) : r.SameCycle u v := by
  classical
  by_contra hcycle
  let T := fun z => S z ∧ r.SameCycle u z
  have hclosed : Closed r T := perm_closed r T (by
    rintro z ⟨hs,hz⟩
    have hzu : z ≠ u := by rintro rfl; exact hu hs
    have hzv : z ≠ v := by rintro rfl; exact hcycle hz
    exact ⟨(hrest z hzu hzv).2 hs, hz.apply_right⟩)
  exact hu ((hclosed u).1 ⟨hru, Perm.SameCycle.rfl.apply_right⟩).1

theorem closed_swap_of_arc [DecidableEq α] (r : Perm α) (S : α → Prop) (u v : α)
    (hu : ¬ S u) (hv : S v) (hru : S (r u)) (hrv : ¬ S (r v))
    (hrest : ∀ z, z ≠ u → z ≠ v → (S (r z) ↔ S z)) :
    Closed (r * swap u v) S := by
  intro z
  rw [Perm.mul_apply]
  by_cases hzu : z = u
  · subst z; simp [hu,hrv]
  by_cases hzv : z = v
  · subst z; simp [hv,hru]
  simpa [swap_apply_of_ne_of_ne hzu hzv] using hrest z hzu hzv

def SplitSafe {n : ℕ} (r a : Perm (Dart n)) : Prop :=
  ∀ x y, x ≠ y → (∃ j : ℕ, (r ^ j) x = y) → connected (r * swap x y) a Finset.univ

private theorem arc_from_swap [DecidableEq α] (r : Perm α) (S : α → Prop) (u v : α)
    (hu : ¬S u) (hv : S v) (h : Closed (r * swap u v) S) : Arc r S := by
  refine ⟨u,v,hu,hv,?_,?_,?_⟩
  · simpa using (h v).2 hv
  · simpa using fun hn => hu ((h u).1 hn)
  · intro z hzu hzv
    simpa [Perm.mul_apply,swap_apply_of_ne_of_ne hzu hzv] using h z

theorem splitSafe_iff_no_arc {n : ℕ} (r a : Perm (Dart n))
    (hconnected : connected r a Finset.univ) :
    SplitSafe r a ↔ ¬ ∃ S : Dart n → Prop, Closed a S ∧ Arc r S := by
  classical
  constructor
  · rintro hs ⟨S,ha,u,v,hu,hv,hru,hrv,hrest⟩
    have huv : u ≠ v := by rintro rfl; exact hu hv
    have hcyc := sameCycle_of_arc r S u v hu hv hru hrest
    have hfail := (not_connected_iff (r * swap u v) a).2
      ⟨S,⟨v,hv⟩,⟨u,hu⟩,closed_swap_of_arc r S u v hu hv hru hrv hrest,ha⟩
    exact hfail (hs u v huv hcyc.exists_nat_pow_eq)
  · intro hno x y _ _
    by_contra hfail
    obtain ⟨S,hp,hn,hr,ha⟩ := (not_connected_iff (r * swap x y) a).1 hfail
    have hdiff : ¬(S x ↔ S y) := by
      intro heq
      apply (not_connected_iff r a).2 ⟨S,hp,hn,?_,ha⟩ hconnected
      intro z
      by_cases hzx : z=x
      · subst z; simpa using (hr y).trans heq.symm
      by_cases hzy : z=y
      · subst z; simpa using (hr x).trans heq
      simpa [Perm.mul_apply,swap_apply_of_ne_of_ne hzx hzy] using hr z
    apply hno
    by_cases hx : S x
    · have hy : ¬S y := fun h => hdiff (iff_of_true hx h)
      rw [swap_comm x y] at hr
      exact ⟨S,ha,arc_from_swap r S y x hy hx hr⟩
    · have hy : S y := by by_contra h; exact hdiff (iff_of_false hx h)
      exact ⟨S,ha,arc_from_swap r S x y hx hy hr⟩

theorem arc_flip {r b : Perm α} {S : α → Prop} (bi : ∀ z, b (b z) = z)
    (bs : Closed b S) (h : Arc r S) : Arc (r * b) S := by
  obtain ⟨u,v,hu,hv,hru,hrv,hrest⟩ := h
  refine ⟨b u,b v,fun h => hu ((bs u).1 h),(bs v).2 hv,?_,?_,?_⟩
  · simpa [Perm.mul_apply,bi] using hru
  · simpa [Perm.mul_apply,bi] using hrv
  · intro z hzu hzv
    have bu : b z ≠ u := by intro hh; exact hzu (by simpa [bi] using congrArg b hh)
    have bv : b z ≠ v := by intro hh; exact hzv (by simpa [bi] using congrArg b hh)
    exact (hrest (b z) bu bv).trans (bs z)

/-- Splitting the labelled map disconnects it exactly when its tree contour
carries a partner-closed set with a single entrance and exit. -/
theorem contour_cut_iff {n : ℕ} (r a b : Perm (Dart n))
    (hc : connected r a Finset.univ)
    (bi : ∀ z, b (b z) = z) (color : ∀ z, b z = z ∨ b z = a z) :
    SplitSafe r a ↔ ¬ ∃ S : Dart n → Prop, Closed a S ∧ Arc (r * b) S := by
  rw [splitSafe_iff_no_arc r a hc]
  have bins (S : Dart n → Prop) (ha : Closed a S) : Closed b S := by
    intro z; rcases color z with h | h
    · simp [h]
    · simpa [h] using ha z
  have cancel : (r * b) * b = r := by ext z; simp [Perm.mul_apply,bi]
  constructor
  · rintro h ⟨S,ha,hs⟩
    exact h ⟨S,ha,cancel ▸ arc_flip bi (bins S ha) hs⟩
  · rintro h ⟨S,ha,hs⟩
    exact h ⟨S,ha,arc_flip bi (bins S ha) hs⟩

def partialPartner {n : ℕ} (a : Perm (Dart n)) (t : Finset (Dart n))
    (invol : a * a = 1) (pair : ∀ z, z ∈ t ↔ a z ∈ t) : Perm (Dart n) :=
  Function.Involutive.toPerm (fun z => if z ∈ t then a z else z) (by
    intro z
    have ha : a (a z) = z := congrArg (fun (p : Perm (Dart n)) => p z) invol
    by_cases hz : z ∈ t
    · simp [hz,(pair z).1 hz,ha]
    · simp [hz])

theorem valid_no_closed_contour_arc {n : ℕ} (d : MapData n) (valid : d.Valid) :
    ∃ b : Perm (Dart n),
      (∀ z, b z = if z ∈ d.tree then d.partner z else z) ∧
      ¬ ∃ S : Dart n → Prop, Closed d.partner S ∧ Arc (d.rotation * b) S := by
  obtain ⟨hai, _, _, _, hconn, hsplit, hpair, _, _⟩ := valid
  let b := partialPartner d.partner d.tree hai hpair
  have hb (z : Dart n) : b z = if z ∈ d.tree then d.partner z else z := rfl
  have bi (z : Dart n) : b (b z) = z := by
    have ha : d.partner (d.partner z) = z :=
      congrArg (fun (p : Perm (Dart n)) => p z) hai
    by_cases hz : z ∈ d.tree
    · simp [hb,hz,(hpair z).1 hz,ha]
    · simp [hb,hz]
  have color (z : Dart n) : b z = z ∨ b z = d.partner z := by
    by_cases hz : z ∈ d.tree <;> simp [hb,hz]
  exact ⟨b,hb,(contour_cut_iff _ _ _ hconn bi color).1 hsplit⟩



end OMA.S_oeis_a006415.Audit

-- RootLabels.lean
namespace OMA.S_oeis_a006415
namespace ChordProof

open Equiv Equiv.Perm

/-- A root-preserving map isomorphism is determined on all darts by its
action at the root. The connectedness is the predicate in the original problem. -/
theorem rooted_iso_unique {n : ℕ} {d : MapData n} (hd : d.Valid)
    (s t : Perm (Dart n)) (r' a' : Perm (Dart n)) (hroot : s 0 = t 0)
    (hsr : ∀ x, s (d.rotation x) = r' (s x)) (htr : ∀ x, t (d.rotation x) = r' (t x))
    (hsa : ∀ x, s (d.partner x) = a' (s x)) (hta : ∀ x, t (d.partner x) = a' (t x)) :
    s = t := by
  apply Equiv.ext
  intro x
  have h := hd.2.2.2.2.1 0 x
  induction h with
  | refl => exact hroot
  | tail _ step ih =>
    rcases step with h | ⟨_, h⟩
    · subst_vars
      exact (hsr _).trans ((congrArg r' ih).trans (htr _).symm)
    · subst_vars
      exact (hsa _).trans ((congrArg a' ih).trans (hta _).symm)

private noncomputable def rep {n : ℕ} (r : Perm (Dart n)) (x : Dart n) : Dart n := by
  classical
  exact (Finset.univ.filter (r.SameCycle x)).min' ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.refl r x⟩⟩

private theorem rep_cycle {n : ℕ} (r : Perm (Dart n)) (x : Dart n) :
    r.SameCycle x (rep r x) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

private theorem rep_le {n : ℕ} (r : Perm (Dart n)) {x y : Dart n} (h : r.SameCycle x y) :
    rep r x ≤ y := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem rep_eq_of_sameCycle {n : ℕ} {r : Perm (Dart n)} {x y : Dart n}
    (h : r.SameCycle x y) : rep r x = rep r y :=
  le_antisymm (rep_le r (h.trans (rep_cycle r y))) (rep_le r (h.symm.trans (rep_cycle r x)))

private theorem rep_fixed_iff {n : ℕ} (r : Perm (Dart n)) (x : Dart n) :
    rep r x = x ↔ ∀ k : ℕ, x ≤ (r ^ k) x := by
  constructor
  · intro h k
    calc
      x = rep r x := h.symm
      _ ≤ (r ^ k) x := rep_le r ⟨(k : ℤ), by simp⟩
  · intro h
    refine le_antisymm (rep_le r (SameCycle.refl r x)) ?_
    obtain ⟨k, hk⟩ := (rep_cycle r x).exists_nat_pow_eq
    exact hk ▸ h k

/-- The min-based cycle count in the original definition is invariant under
arbitrary changes of dart labels, even though a change need not preserve order. -/
theorem cycles_conj {n : ℕ} (g r : Perm (Dart n)) :
    cycles (g * r * g⁻¹) = cycles r := by
  classical
  let r' := g * r * g⁻¹
  let F (p : Perm (Dart n)) := Finset.univ.filter fun x => ∀ k : ℕ, x ≤ (p ^ k) x
  have hav (p : Perm (Dart n)) (x : Dart n) : x ∈ F p ↔ rep p x = x := by
    simp [F, rep_fixed_iff]
  change (F r').card = (F r).card
  apply Finset.card_bij' (fun x _ => rep r (g⁻¹ x)) (fun y _ => rep r' (g y))
  · intro x _
    exact (hav _ _).2 (rep_eq_of_sameCycle (rep_cycle r _).symm)
  · intro y _
    exact (hav _ _).2 (rep_eq_of_sameCycle (rep_cycle r' _).symm)
  · intro x hx
    apply (rep_eq_of_sameCycle (y := x) ?_).trans ((hav _ _).1 hx)
    simpa [r'] using (rep_cycle r (g⁻¹ x)).symm.conj (g := g)
  · intro y hy
    apply (rep_eq_of_sameCycle (y := y) ?_).trans ((hav _ _).1 hy)
    have hc := (rep_cycle r' (g y)).symm
    simpa [r', sameCycle_conj] using hc

/-- Relabel all darts. -/
noncomputable def relabel {n : ℕ} (g : Perm (Dart n)) (d : MapData n) : MapData n where
  rotation := g * d.rotation * g⁻¹
  partner := g * d.partner * g⁻¹
  tree := d.tree.map g.toEmbedding

theorem connected_relabel {n : ℕ} {r a : Perm (Dart n)} {E : Finset (Dart n)}
    (g : Perm (Dart n)) (h : connected r a E) :
    connected (g*r*g⁻¹) (g*a*g⁻¹) (E.map g.toEmbedding) := by
  intro x y
  obtain ⟨x, rfl⟩ := g.surjective x
  obtain ⟨y, rfl⟩ := g.surjective y
  refine Relation.ReflTransGen.lift (fun z => g z) ?_ x y (h x y)
  intro u v huv
  rcases huv with hr | ⟨he, ha⟩
  · left
    simp [mul_apply, hr]
  · right
    exact ⟨by simpa using he, by simp [mul_apply, ha]⟩

theorem valid_relabel {n : ℕ} {d : MapData n} (g : Perm (Dart n)) (h : d.Valid) :
    (relabel g d).Valid := by
  classical
  rcases h with ⟨hpair, hne, hv, hf, hconn, hsplit, htree, hsize, hspan⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  unfold relabel
  simp only
  refine ⟨?_, ?_, (cycles_conj _ _).trans hv, ?_, ?_, ?_, ?_, ?_, connected_relabel g hspan⟩
  · calc
      (g * d.partner * g⁻¹) * (g * d.partner * g⁻¹) = g * (d.partner * d.partner) * g⁻¹ := by group
      _ = 1 := by simp [hpair]
  · intro x hx
    obtain ⟨y, rfl⟩ := g.surjective x
    exact hne y (by simpa [mul_apply] using hx)
  · rw [show (g * d.rotation * g⁻¹) * (g * d.partner * g⁻¹) = g * (d.rotation * d.partner) * g⁻¹ by group]
    exact (cycles_conj _ _).trans hf
  · simpa using connected_relabel g hconn
  · intro x y hxy hp
    obtain ⟨x, rfl⟩ := g.surjective x
    obtain ⟨y, rfl⟩ := g.surjective y
    have hxy' : x ≠ y := by simpa using hxy
    have hp' : ∃ k : ℕ, (d.rotation^k) x = y := by
      simpa [conj_pow, mul_apply] using hp
    have hc := connected_relabel g (hsplit x y hxy' hp')
    have hg : g * (d.rotation * Equiv.swap x y) * g⁻¹ =
        (g * d.rotation * g⁻¹) * Equiv.swap (g x) (g y) := by
      rw [show g * (d.rotation * Equiv.swap x y) * g⁻¹ =
        (g * d.rotation * g⁻¹) * ((g * Equiv.swap x y) * g⁻¹) by group]
      rw [mul_swap_eq_swap_mul]
      group
    simpa [hg] using hc
  · intro x
    obtain ⟨x, rfl⟩ := g.surjective x
    simpa [mul_apply] using htree x
  · simpa using hsize

abbrev RootGroup (n : ℕ) := MulAction.stabilizer (Perm (Dart n)) (0 : Dart n)
abbrev ValidMaps (n : ℕ) := {d : MapData n // d.Valid}

instance (n : ℕ) : Finite (MapData n) := Finite.of_injective
  (fun d : MapData n => (d.rotation, d.partner, d.tree)) (by
    intro d e h
    cases d
    cases e
    simpa using h)

noncomputable instance (n : ℕ) : MulAction (RootGroup n) (ValidMaps n) where
  smul g d := ⟨relabel g.val d.val, valid_relabel g.val d.property⟩
  one_smul d := by
    apply Subtype.ext
    change relabel 1 d.val = d.val
    cases d with
    | mk d hd => cases d; simp [relabel]; exact Finset.map_refl
  mul_smul g k d := by
    apply Subtype.ext
    change relabel (g.val*k.val) d.val = relabel g.val (relabel k.val d.val)
    cases d with
    | mk d hd => cases d; simp [relabel, mul_assoc, Finset.map_map]; rfl

abbrev RootedClasses (n : ℕ) := MulAction.orbitRel.Quotient (RootGroup n) (ValidMaps n)

theorem root_smul_free {n : ℕ} (g : RootGroup n) (d : ValidMaps n) (hg : g • d = d) : g = 1 := by
  apply Subtype.ext
  have h : relabel g.val d.val = d.val := congrArg Subtype.val hg
  apply rooted_iso_unique d.property g.val 1 d.val.rotation d.val.partner g.property
  · intro x
    have h' := congrArg (fun e : MapData n => e.rotation (g.val x)) h
    simpa [relabel, mul_apply] using h'
  · intro x; rfl
  · intro x
    have h' := congrArg (fun e : MapData n => e.partner (g.val x)) h
    simpa [relabel, mul_apply] using h'
  · intro x; rfl

theorem card_rootGroup (n : ℕ) :
    Nat.card (RootGroup n) = (2 * (n + 3) - 1).factorial := by
  classical
  let α := Dart n
  let _ : Fintype (RootGroup n) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit (Perm α) (0 : α)) := Fintype.ofFinite _
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Perm α) (0 : α)
  have horb : Fintype.card (MulAction.orbit (Perm α) (0 : α)) = 2 * (n + 3) := by
    rw [Fintype.card_congr (Equiv.setCongr (MulAction.orbit_eq_univ (Perm α) (0 : α)))]
    simp [α, Dart]
  rw [horb, Fintype.card_perm] at h
  have hs : Fintype.card α = 2 * (n + 3) := by simp [α, Dart]
  rw [hs] at h
  have hp : 0 < 2 * (n + 3) := by omega
  have hf : (2*(n+3)).factorial = (2*(n+3)) * (2*(n+3)-1).factorial := by
    simpa [Nat.sub_add_cancel hp] using Nat.factorial_succ (2*(n+3)-1)
  rw [hf] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_left hp h

/-- The division in the original mapCount is precisely the number of orbits
of valid labelled triples under relabellings fixing the root dart. -/
theorem mapCount_eq_card_rootedClasses (n : ℕ) : mapCount n = Nat.card (RootedClasses n) := by
  classical
  let G := RootGroup n
  let V := ValidMaps n
  let _ : Fintype G := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype (RootedClasses n) := Fintype.ofFinite _
  let _ (v : V) : Fintype (MulAction.stabilizer G v) := Fintype.ofFinite _
  have hstab (v : V) : Fintype.card (MulAction.stabilizer G v) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨1, fun g => ?_⟩
    apply Subtype.ext
    exact root_smul_free g.val v g.property
  have h := MulAction.card_eq_sum_card_group_div_card_stabilizer G V
  simp only [hstab, Nat.div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change Nat.card V / _ = Nat.card (RootedClasses n)
  rw [← card_rootGroup, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (congrArg (fun k => k / Fintype.card G) h).trans (Nat.mul_div_cancel _ Fintype.card_pos)

abbrev RedLabelled (n : ℕ) := {d : ValidMaps n // (0 : Dart n) ∉ d.val.tree}

private theorem red_preserved {n : ℕ} (g : RootGroup n) {d : ValidMaps n}
    (h : (0 : Dart n) ∉ d.val.tree) : (0 : Dart n) ∉ (g • d).val.tree := by
  change (0 : Dart n) ∉ d.val.tree.map g.val.toEmbedding
  rw [← show g.val 0 = 0 from g.property]
  simpa using h

noncomputable instance (n : ℕ) : MulAction (RootGroup n) (RedLabelled n) where
  smul g d := ⟨g • d.val, red_preserved g d.property⟩
  one_smul d := Subtype.ext (one_smul (RootGroup n) d.val)
  mul_smul g h d := Subtype.ext (mul_smul g h d.val)

/-- Genuine maps with a root dart outside the distinguished spanning tree,
modulo every root-preserving relabelling. -/
abbrev RedRootedClasses (n : ℕ) := MulAction.orbitRel.Quotient (RootGroup n) (RedLabelled n)

private theorem free_card (G V : Type) [Group G] [Finite G] [Finite V] [MulAction G V]
    (free : ∀ (g : G) (v : V), g • v = v → g = 1) :
    Nat.card V = Nat.card (MulAction.orbitRel.Quotient G V) * Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofFinite _
  let _ (v : V) : Fintype (MulAction.stabilizer G v) := Fintype.ofFinite _
  have hstab (v : V) : Fintype.card (MulAction.stabilizer G v) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨1, fun g => Subtype.ext (free g.val v g.property)⟩
  have h := MulAction.card_eq_sum_card_group_div_card_stabilizer G V
  simp only [hstab, Nat.div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h

private noncomputable def swapRoot {n : ℕ} (x : Dart n) (d : ValidMaps n) : ValidMaps n :=
  ⟨relabel (Equiv.swap 0 x) d.val, valid_relabel _ d.property⟩

private theorem swapRoot_twice {n : ℕ} (x : Dart n) (d : ValidMaps n) :
    swapRoot x (swapRoot x d) = d := by
  apply Subtype.ext
  change relabel _ (relabel _ d.val) = d.val
  cases d with
  | mk d hd =>
    cases d
    simp [relabel, Finset.map_map, mul_assoc]
    ext z
    simp

private noncomputable def swapMark (n : ℕ) : (ValidMaps n × Dart n) ≃ (ValidMaps n × Dart n) where
  toFun v := (swapRoot v.2 v.1, v.2)
  invFun v := (swapRoot v.2 v.1, v.2)
  left_inv := fun v => Prod.ext (swapRoot_twice v.2 v.1) rfl
  right_inv := fun v => Prod.ext (swapRoot_twice v.2 v.1) rfl

private theorem red_dart_count {n : ℕ} (d : ValidMaps n) :
    Nat.card {x : Dart n // x ∉ d.val.tree} = 6 := by
  classical
  have hd : d.val.tree.card = 2*n := d.property.2.2.2.2.2.2.2.1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp [Dart, hd]
  omega

private theorem double_mark_labelled (n : ℕ) :
    Nat.card (ValidMaps n) * 6 = Nat.card (RedLabelled n) * (2*(n+3)) := by
  classical
  let V := ValidMaps n
  let H := Dart n
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype (RedLabelled n) := Fintype.ofFinite _
  let P (d : V) (x : H) := x ∉ d.val.tree
  let Q (p : V × H) := (0 : H) ∉ p.1.val.tree
  let e : {p : V × H // P p.1 p.2} ≃ {p : V × H // Q p} :=
    (swapMark n).subtypeEquiv (fun p => by
      change p.2 ∉ p.1.val.tree ↔ 0 ∉ p.1.val.tree.map (Equiv.swap 0 p.2).toEmbedding
      rw [← show (Equiv.swap (0:H) p.2) p.2 = 0 from Equiv.swap_apply_right _ _]
      simp)
  let full : (Σ d : V, {x : H // P d x}) ≃ RedLabelled n × H :=
    ((Equiv.subtypeProdEquivSigmaSubtype P).symm.trans e).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (α := V) (β := H) (p := fun d => (0 : H) ∉ d.val.tree))
  have h := Fintype.card_congr full
  have hred (d : V) : Fintype.card {x : H // P d x} = 6 := by
    simpa only [Nat.card_eq_fintype_card] using red_dart_count d
  simp only [Fintype.card_sigma, Fintype.card_prod, hred, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h.trans (congrArg (Fintype.card (RedLabelled n) * ·) (Fintype.card_fin _))

/-- Restoring an arbitrary root from a red root, as an unconditional theorem
about the original mapCount and genuinely rooted map isomorphism classes. -/
theorem red_root_ratio (n : ℕ) :
    6 * mapCount n = (2*(n+3)) * Nat.card (RedRootedClasses n) := by
  have ha := free_card (RootGroup n) (ValidMaps n) root_smul_free
  have hr := free_card (RootGroup n) (RedLabelled n) (fun g d h =>
    root_smul_free g d.val (congrArg Subtype.val h))
  have h := double_mark_labelled n
  rw [ha, hr] at h
  rw [mapCount_eq_card_rootedClasses]
  have hg : 0 < Nat.card (RootGroup n) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    6 * Nat.card (RootedClasses n) * Nat.card (RootGroup n) =
        Nat.card (RootedClasses n) * Nat.card (RootGroup n) * 6 := by ac_rfl
    _ = Nat.card (RedRootedClasses n) * Nat.card (RootGroup n) * (2*(n+3)) := h
    _ = (2*(n+3)) * Nat.card (RedRootedClasses n) * Nat.card (RootGroup n) := by ac_rfl

end ChordProof
end OMA.S_oeis_a006415

-- SixSlots.lean
/-! A verified small census for the six red slots model of OMA.S_oeis_a006415.
    An edge is an unordered pair in increasing order. -/
namespace OMA.S_oeis_a006415.SixSlots

abbrev Slot := Fin 6
abbrev Edge := Slot × Slot

def slots : List Slot := List.finRange 6

def edges : List Edge :=
  slots.flatMap fun a => (slots.filter fun b => a < b).map (a, ·)

def boundary (e : Edge) : Bool :=
  e.2.val = e.1.val + 1 || (e.1.val = 0 && e.2.val = 5)

def pairings : Nat → List Slot → List (List Edge)
  | 0, xs => if xs.isEmpty then [[]] else []
  | _ + 1, [] => []
  | n + 1, a :: xs => xs.flatMap fun b =>
      (pairings n (xs.erase b)).map fun rest => (a,b) :: rest

def reds : List (List Edge) := pairings 3 slots

/-- Alternation of edges of the same color on the cycle. -/
def cross (e f : Edge) : Bool :=
  (e.1 < f.1 && f.1 < e.2 && e.2 < f.2) ||
  (f.1 < e.1 && e.1 < f.2 && f.2 < e.2)

/-- The red ends inside the blue arc from gap i to gap j are i+1,...,j. -/
def meets (r b : Edge) : Bool :=
  (b.1 < r.1 && r.1 ≤ b.2) != (b.1 < r.2 && r.2 ≤ b.2)

def pairMate (r : List Edge) (i : Slot) : Slot :=
  match r.find? (fun e => e.1 == i || e.2 == i) with
  | some e => if e.1 == i then e.2 else e.1
  | none => i

def faceNext (r : List Edge) (i : Slot) : Slot := pairMate r i + 1

/-- One least slot per cycle of the six-slot face permutation. -/
def faces (r : List Edge) : Nat :=
  (slots.filter fun i => (List.range 6).all fun j =>
    decide (i ≤ ((faceNext r)^[j]) i)).length

def torusReds : List (List Edge) := reds.filter fun r => faces r == 2

/-- A noncrossing blue chord with no red neighbor is isolated.  Otherwise
    suppress blue vertices, joining two reds when they share a blue neighbor.
    A graph on three red vertices is connected exactly when none is isolated. -/
def joined (r b : List Edge) : Bool :=
  (b.all fun f => r.any fun e => meets e f) &&
  (r.all fun e => r.any fun g =>
    e != g && (cross e g || b.any fun f => meets e f && meets g f))

def noncrossing (b : List Edge) : Bool := b.all fun e => b.all fun f => !cross e f

/-- Enumerate all noncrossing subsets by include/exclude on their first edge. -/
def supports : List Edge → List (List Edge)
  | [] => [[]]
  | e :: es =>
    let rest := supports es
    rest ++ (rest.filter fun bs => bs.all fun f => !cross e f).map (e :: ·)

def counts (ss : List (List Edge)) : List Nat :=
  let all := torusReds.flatMap fun r => ss.filter (joined r)
  (List.range 10).map fun k => all.countP fun b => b.length == k

def diagCounts : List Nat := counts (supports (edges.filter fun e => !boundary e))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem red_geometry :
    reds.length = 15 ∧ torusReds.length = 10 ∧
    (reds.all fun r => (faces r == 2) == (r.any fun e => r.any (cross e))) = true ∧
    (reds.all fun r => (edges.filter boundary).all fun e =>
      (r.filter fun f => meets f e).length == 1) = true ∧
    ((edges.filter boundary).all fun e => edges.all fun f => !cross e f) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem diagonals_verified :
    diagCounts = [4, 54, 150, 110, 0, 0, 0, 0, 0, 0] := by decide

/-- One can choose any subset of the six sides; each is a pendant blue vertex.
    The binomial counts all such subsets of the prescribed size. -/
def sideExtension (n : Nat) : Nat :=
  ((List.range (n+1)).map fun j => diagCounts[j]! * Nat.choose 6 (n-j)).sum

theorem histogram_verified :
    (List.range 10).map sideExtension = [4,78,534,1900,4050,5484,4778,2604,810,110] := by
  unfold sideExtension
  rw [diagonals_verified]
  decide

end OMA.S_oeis_a006415.SixSlots

-- Chords.lean
namespace OMA.S_oeis_a006415.Audit

open Equiv
variable {N : ℕ}
abbrev Point (N : ℕ) := Fin (N+1)

def Between (p q z : ℕ) : Prop := (p < z ∧ z < q) ∨ (q < z ∧ z < p)

def Alternates (p q x y : ℕ) : Prop :=
  (Between p q x ↔ ¬ Between p q y) ∧ (Between x y p ↔ ¬ Between x y q)

def Cross (a : Perm (Point N)) (x y : Point N) : Prop :=
  Alternates x.val (a x).val y.val (a y).val

def Bond (a : Perm (Point N)) (x y : Point N) : Prop := a x = y ∨ Cross a x y

def ChordConnected (a : Perm (Point N)) : Prop := ∀ x y, Relation.EqvGen (Bond a) x y

def OrderConvex (S : Point N → Prop) : Prop :=
  ∀ x y z, S x → S z → x ≤ y → y ≤ z → S y

private theorem cross_of_disagreement {p q x y : ℕ}
    (hx : x ≠ p) (hx' : x ≠ q) (hy : y ≠ p) (hy' : y ≠ q)
    (hd : ¬(Between p q x ↔ Between p q y)) : Alternates p q x y := by
  unfold Alternates Between at *
  omega

private theorem same_side_of_cross {p q x x' y y' : ℕ}
    (hx : Between p q x ↔ Between p q x')
    (hy : Between p q y ↔ Between p q y')
    (hc : Alternates x x' y y') : Between p q x ↔ Between p q y := by
  unfold Alternates Between at *
  omega

private theorem equivGen_invariant {α : Type*} {E : α → α → Prop}
    {P : α → Prop} (he : ∀ x y, E x y → (P x ↔ P y)) {x y : α}
    (h : Relation.EqvGen E x y) : P x ↔ P y := by
  induction h with
  | rel x y h => exact he x y h
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

/-- Disconnection is equivalent to the existence of a nonempty proper ordinary
interval closed under the matching. The interval can be chosen to omit dart zero. -/
theorem chordConnected_iff {a : Perm (Point N)} :
    ChordConnected a ↔ ¬ ∃ S : Point N → Prop,
      (∃ x, S x) ∧ ¬ S 0 ∧ Closed a S ∧ OrderConvex S := by
  classical
  constructor
  · rintro h ⟨S,⟨x,hx⟩,hy,ha,cv⟩
    have forb (p q : Point N) (hp : S p) (hq : ¬S q) : ¬Cross a p q := by
      intro hc
      have no (t : Point N) (ht : ¬ S t) : ¬ Between p.val (a p).val t.val := by
        rintro (⟨hpt,hta⟩|⟨hat,htp⟩)
        · exact ht (cv p t (a p) hp ((ha p).2 hp) hpt.le hta.le)
        · exact ht (cv (a p) t p ((ha p).2 hp) hp hat.le htp.le)
      exact ((hc.1).2 (no (a q) (fun h => hq ((ha q).1 h)))) |> no q hq
    have hedge (p q : Point N) (e : Bond a p q) : S p ↔ S q := by
      rcases e with h | hc
      · subst q; exact (ha p).symm
      · by_cases hp : S p <;> by_cases hq : S q
        · exact iff_of_true hp hq
        · exact (forb p q hp hq hc).elim
        · exact (forb q p hq hp ⟨hc.2,hc.1⟩).elim
        · exact iff_of_false hp hq
    exact hy ((equivGen_invariant hedge (h x 0)).1 hx)
  · intro hnot
    by_contra disconnected
    let C : Point N → Prop := fun z => Relation.EqvGen (Bond a) 0 z
    have c0 : C 0 := .refl _
    have ce {p q : Point N} (h : Bond a p q) : C p ↔ C q := by
      have eg := Relation.EqvGen.rel p q h
      exact ⟨fun u => .trans _ _ _ u eg, fun u => .trans _ _ _ u (.symm _ _ eg)⟩
    have cp (p : Point N) : C p ↔ C (a p) := ce (.inl rfl)
    obtain ⟨w,hw⟩ : ∃ w, ¬ C w := by
      by_contra! hall
      exact disconnected (fun x y => .trans _ _ _ (.symm _ _ (hall x)) (hall y))
    have cavity (z : Point N) (hz : ¬C z) (e : Point N) (he : C e) :
        ¬ Between z.val (a z).val e.val := by
      let I : Point N → Prop := fun t => Between z.val (a z).val t.val
      have noend (t : Point N) (ht : C t) : t.val ≠ z.val ∧ t.val ≠ (a z).val := by
        constructor
        · intro heq; exact hz (Fin.ext heq ▸ ht)
        · intro heq; exact hz ((cp z).2 (Fin.ext heq ▸ ht))
      have side (t : Point N) (ht : C t) : I t ↔ I (a t) := by
        by_contra h
        have alt := cross_of_disagreement (noend t ht).1 (noend t ht).2
            (noend (a t) ((cp t).1 ht)).1 (noend (a t) ((cp t).1 ht)).2 h
        exact hz ((ce (show Bond a z t from .inr alt)).2 ht)
      have constant (p q : Point N) (h : Bond a p q) : (C p ∧ I p) ↔ (C q ∧ I q) := by
        have hmem := ce h
        by_cases hp : C p
        · have hq := hmem.1 hp
          rcases h with ep | alt
          · subst q; simpa [hp,hq] using side p hp
          · simpa [hp,hq] using same_side_of_cross (side p hp) (side q hq) alt
        · have hq : ¬ C q := fun h => hp (hmem.2 h)
          simp [hp,hq]
      have hEq := equivGen_invariant (P:=fun t => C t ∧ I t) constant he
      have nz : ¬ I 0 := by simp [I,Between]
      exact fun h => nz (hEq.2 ⟨he,h⟩).2
    let S : Point N → Prop := fun z => ¬ C z ∧ ∀ e, C e → (e.val ≤ z.val ↔ e.val ≤ w.val)
    have sw : S w := ⟨hw,fun _ _ => Iff.rfl⟩
    have s0 : ¬ S 0 := fun hs => hs.1 c0
    have stable (z : Point N) (hs : S z) : S (a z) := by
      have hn : ¬C (a z) := fun h => hs.1 ((cp z).2 h)
      refine ⟨hn,fun e he => ?_⟩
      have h1 := cavity z hs.1 e he
      have h2 := hs.2 e he
      have ne1 : e.val ≠ z.val := fun h => hs.1 (Fin.ext h ▸ he)
      have ne2 : e.val ≠ (a z).val := fun h => hn (Fin.ext h ▸ he)
      unfold Between at h1
      omega
    have cv : OrderConvex S := by
      intro x y z sx sz hxy hyz
      have xy : x.val ≤ y.val := hxy
      have yz : y.val ≤ z.val := hyz
      constructor
      · intro cy
        have h1 := sx.2 y cy
        have h2 := sz.2 y cy
        have e : y=x := Fin.ext (by omega)
        exact sx.1 (e ▸ cy)
      · intro e he
        have h1 := sx.2 e he
        have h2 := sz.2 e he
        omega
    exact hnot ⟨S,⟨w,sw⟩,s0,perm_closed a S stable,cv⟩


end OMA.S_oeis_a006415.Audit

-- AllSizes.lean
namespace OMA.S_oeis_a006415.SixSlots

/-- Multiplicities of s present chord types are positive with sum n.
    For n>0 they are counted by choosing s-1 cuts in n-1 gaps. -/
def redRooted (n : Nat) : Nat :=
  let h := (List.range 10).map sideExtension
  match n with
  | 0 => h[0]!
  | m+1 => ((List.range 9).map fun i => h[i+1]! * Nat.choose m i).sum

private theorem redRooted_succ (m : Nat) :
    redRooted (m+1) = 78 * m.choose 0 + 534 * m.choose 1 +
      1900 * m.choose 2 + 4050 * m.choose 3 + 5484 * m.choose 4 +
      4778 * m.choose 5 + 2604 * m.choose 6 + 810 * m.choose 7 +
      110 * m.choose 8 := by
  unfold redRooted
  rw [histogram_verified]
  change 78 * m.choose 0 + (534 * m.choose 1 + (1900 * m.choose 2 +
    (4050 * m.choose 3 + (5484 * m.choose 4 + (4778 * m.choose 5 +
    (2604 * m.choose 6 + (810 * m.choose 7 + (110 * m.choose 8 + 0)))))))) = _
  omega

/-- The cycle-rooted support model, for every size, in the four-term binomial basis. -/
theorem redRooted_basis (n : Nat) : redRooted n =
    4 * (n+5).choose 5 + 54 * (n+5).choose 6 +
    150 * (n+5).choose 7 + 110 * (n+5).choose 8 := by
  cases n with
  | zero =>
    unfold redRooted
    rw [histogram_verified]
    decide
  | succ m =>
    rw [redRooted_succ]
    simp only [Nat.succ_add, Nat.choose_succ_succ, Nat.choose_zero_right]
    simp only [Nat.succ_eq_add_one]
    ring

/-- Both sides count a red mark and an arbitrary dart after multiplication by 6. -/
theorem redRooted_irvine (n : Nat) :
    (2*n+6) * redRooted n = 6 * irvine n := by
  rw [redRooted_basis]
  have h := OMA.S_oeis_a006415.census_identity n
  zify
  linear_combination 2 * h

/-- An explicit interface to the existing independently defined dart count.
    The hypothesis is the geometric double-counting bijection, not a computation. -/
theorem irvine_of_marking (bridge : ∀ n, 6 * mapCount n = (2*n+6) * redRooted n) :
    IrvineConjecture := by
  intro n
  have h := (bridge n).trans (redRooted_irvine n)
  omega

end OMA.S_oeis_a006415.SixSlots

-- Intervals.lean
namespace OMA.S_oeis_a006415.Audit
open Equiv
variable {N : ℕ}

private theorem rot_constant {P : Point N → Prop} (h : Closed (finRotate (N+1)) P) :
    ∀ z : Point N, P z ↔ P 0 := by
  have walk (j : ℕ) : ∀ hj : j ≤ N, P ⟨j,by omega⟩ ↔ P 0 := by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      let z : Point N := ⟨j,by omega⟩
      have ne : z ≠ Fin.last N := by
        intro e
        have he := congrArg Fin.val e
        simp [z] at he
        omega
      have next : finRotate (N+1) z = ⟨j+1,by omega⟩ := Fin.ext (coe_finRotate_of_ne_last ne)
      rw [← next]
      exact (h z).trans (ih (by omega))
  exact fun z => walk z.val (by omega)

private def Segment (u v z : Point N) : Prop := u.val < z.val ∧ z.val ≤ v.val

private theorem segment_cut (u v : Point N) (huv : u < v) :
    ¬ Segment u v u ∧ Segment u v v ∧ Segment u v (finRotate _ u) ∧
    ¬ Segment u v (finRotate _ v) ∧
    ∀ z, z ≠ u → z ≠ v → (Segment u v (finRotate _ z) ↔ Segment u v z) := by
  have huv' : u.val < v.val := huv
  have une : u ≠ Fin.last N := by
    intro e; have he := congrArg Fin.val e; simp at he; omega
  unfold Segment
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [coe_finRotate_of_ne_last une]; omega
  · rw [coe_finRotate]; split <;> omega
  · intro z hzu hzv
    have nzu : z.val ≠ u.val := fun e => hzu (Fin.ext e)
    have nzv : z.val ≠ v.val := fun e => hzv (Fin.ext e)
    rw [coe_finRotate]
    split
    · rename_i e; have he := congrArg Fin.val e; simp at he; omega
    · omega

private theorem arc_is_segment (S : Point N → Prop) (u v : Point N) (huv : u < v)
    (hu : ¬S u) (hv : S v) (hru : S (finRotate _ u)) (hrv : ¬S (finRotate _ v))
    (hs : ∀ z, z ≠ u → z ≠ v → (S (finRotate _ z) ↔ S z)) :
    ∀ z, S z ↔ Segment u v z := by
  obtain ⟨ju,jv,jru,jrv,hj⟩ := segment_cut u v huv
  let P := fun z => (S z ↔ Segment u v z)
  have stable : Closed (finRotate _) P := by
    intro z
    by_cases zu : z=u
    · subst z; exact iff_of_true (iff_of_true hru jru) (iff_of_false hu ju)
    by_cases zv : z=v
    · subst z; exact iff_of_true (iff_of_false hrv jrv) (iff_of_true hv jv)
    exact iff_congr (hs z zu zv) (hj z zu zv)
  have init : P u := iff_of_false hu ju
  exact fun z => (rot_constant stable z).2 ((rot_constant stable u).1 init)

private theorem segment_convex (u v : Point N) : OrderConvex (Segment u v) := by
  rintro x y z ⟨hx,_⟩ ⟨_,hz⟩ xy yz
  exact ⟨lt_of_lt_of_le hx (show x.val ≤ y.val from xy),
      le_trans (show y.val ≤ z.val from yz) hz⟩

private theorem interval_to_arc (S : Point N → Prop)
    (nonempty : ∃ z, S z) (h0 : ¬ S 0) (hc : OrderConvex S) : Arc (finRotate _) S := by
  classical
  let F := Finset.univ.filter S
  have mem (z : Point N) : z ∈ F ↔ S z := by simp [F]
  obtain ⟨z,hz⟩ := nonempty
  have hne : F.Nonempty := ⟨z,(mem z).2 hz⟩
  let lo := F.min' hne
  let hi := F.max' hne
  have hLo : S lo := (mem _).1 (F.min'_mem _)
  have hHi : S hi := (mem _).1 (F.max'_mem _)
  have hlo : 0 < lo.val := by
    by_contra! neg
    have ez : lo = 0 := Fin.ext (show lo.val = 0 by omega)
    exact h0 (ez ▸ hLo)
  let u : Point N := ⟨lo.val - 1,by have := lo.isLt; omega⟩
  have up : u.val + 1 = lo.val := by dsimp [u]; omega
  have lh : lo ≤ hi := F.min'_le_max' hne
  have uh : u < hi := by change u.val < hi.val; have ll : lo.val ≤ hi.val := lh; omega
  have equals (k : Point N) : S k ↔ Segment u hi k := by
    constructor
    · intro hk
      have x : lo.val ≤ k.val := F.min'_le _ ((mem _).2 hk)
      have y : k.val ≤ hi.val := F.le_max' _ ((mem _).2 hk)
      exact ⟨by omega,y⟩
    · rintro ⟨q,e⟩
      exact hc lo k hi hLo hHi (show lo.val ≤ k.val by omega) e
  obtain ⟨ju,jv,jru,jrv,jrest⟩ := segment_cut u hi uh
  exact ⟨u,hi,fun h => ju ((equals _).1 h),(equals _).2 jv,(equals _).2 jru,
    fun h => jrv ((equals _).1 h),fun k ku kv =>
    ((equals _).trans (jrest _ ku kv)).trans (equals _).symm⟩

private theorem ordered_obstruction (a : Perm (Point N)) (S : Point N → Prop)
    (ha : Closed a S) (u v : Point N) (huv : u < v)
    (hu : ¬S u) (hv : S v) (hru : S (finRotate _ u)) (hrv : ¬S (finRotate _ v))
    (hs : ∀ z, z ≠ u → z ≠ v → (S (finRotate _ z) ↔ S z)) :
    ∃ T : Point N → Prop, (∃ w, T w) ∧ ¬ T 0 ∧ Closed a T ∧ OrderConvex T := by
  have e := arc_is_segment S u v huv hu hv hru hrv hs
  refine ⟨Segment u v,⟨v,(e v).1 hv⟩,?_,?_,segment_convex u v⟩
  · simp [Segment]
  · intro z; exact ((e _).symm.trans (ha z)).trans (e _)

/-- A dart-matching intersection graph is connected precisely when its oriented
circle has no matching-invariant proper interval. -/
theorem chordConnected_iff_no_arc (a : Perm (Point N)) :
    ChordConnected a ↔ ¬ ∃ S : Point N → Prop, Closed a S ∧ Arc (finRotate _) S := by
  classical
  rw [chordConnected_iff]
  constructor
  · rintro h ⟨S,ha,u,v,hu,hv,hru,hrv,hrest⟩
    apply h
    rcases lt_trichotomy u v with lt | eq | gt
    · exact ordered_obstruction a S ha u v lt hu hv hru hrv hrest
    · exact (hu (eq ▸ hv)).elim
    · apply ordered_obstruction a (fun t => ¬ S t) (fun z => not_congr (ha z)) v u gt
      · exact fun hn => hn hv
      · exact hu
      · exact hrv
      · exact fun hn => hn hru
      · exact fun z zv zu => not_congr (hrest z zu zv)
  · rintro h ⟨S,nonempty,hz,ha,hconv⟩
    exact h ⟨S,ha,interval_to_arc S nonempty hz hconv⟩

private theorem transport_obstruction {α β : Type*} (e : α ≃ β)
    {a c : Perm α} {a' c' : Perm β} (ha : ∀ z, e (a z) = a' (e z))
    (hc : ∀ z, e (c z) = c' (e z))
    (h : ∃ S : α → Prop, Closed a S ∧ Arc c S) :
    ∃ T : β → Prop, Closed a' T ∧ Arc c' T := by
  obtain ⟨S,hsa,u,v,hu,hv,hcu,hcv,hrest⟩ := h
  let T := fun x => S (e.symm x)
  have t (x : α) : T (e x) ↔ S x := by simp [T]
  refine ⟨T,?_,e u,e v,fun h => hu ((t u).1 h),(t v).2 hv,?_,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← ha z]
    exact ((t _).trans (hsa z)).trans (t z).symm
  · rw [← hc u]; exact (t _).2 hcu
  · rw [← hc v]; exact fun h => hcv ((t _).1 h)
  · intro y yu yv
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← hc z]
    exact ((t _).trans (hrest _ (fun h => yu (congrArg e h))
      (fun h => yv (congrArg e h)))).trans (t _).symm

/-- Under any indexing that reads the tree contour in cyclic order, the
original MapData vertex-split predicate is exactly chord-intersection
connectivity. No degree restriction or free-action hypothesis is needed. -/
theorem splitSafe_iff_chordConnected {n N : ℕ} (r a b : Perm (Dart n))
    (e : Dart n ≃ Point N) (a' : Perm (Point N))
    (ha : ∀ z, e (a z) = a' (e z)) (hc : ∀ z, e ((r * b) z) = finRotate _ (e z))
    (conn : connected r a Finset.univ) (bi : ∀ z, b (b z) = z)
    (color : ∀ z, b z = z ∨ b z = a z) : SplitSafe r a ↔ ChordConnected a' := by
  rw [contour_cut_iff r a b conn bi color,chordConnected_iff_no_arc]
  have rev {p : Perm (Dart n)} {q : Perm (Point N)} (h : ∀ z, e (p z) = q (e z))
      (y : Point N) : e.symm (q y) = p (e.symm y) := by
    apply e.injective
    simpa using (h (e.symm y)).symm
  exact not_congr ⟨transport_obstruction e ha hc,
    transport_obstruction e.symm (rev ha) (rev hc)⟩



end OMA.S_oeis_a006415.Audit

-- WeightedSupports.lean
namespace OMA.S_oeis_a006415.SixSlots

/-- Actual labelled red pairings together with their allowed diagonal subsets. -/
def diagonalEntries (j : Nat) : Finset (List Edge × List Edge) :=
  (torusReds.flatMap fun r =>
    ((supports (edges.filter fun e => !boundary e)).filter fun b =>
      b.length == j && joined r b).map (r, ·)).toFinset

def hexSides : Finset Edge := (edges.filter boundary).toFinset

/-- A red pairing, a geometric diagonal support and a set of sides, totalling k blue types. -/
abbrev Shape (k : Nat) :=
  (j : Fin (k+1)) × (diagonalEntries j) × (hexSides.powersetCard (k-j))

private def diagonalNumbers : List Nat := [4,54,150,110,0,0,0,0,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem diagonalEntries_card :
    ∀ j : Fin 10, (diagonalEntries j).card = diagonalNumbers[j.val]! := by decide

private theorem shape_card (k : Fin 10) :
    Fintype.card (Shape k) = ((List.range 10).map sideExtension)[k.val]! := by
  simp only [Shape, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
    Finset.card_powersetCard]
  have h (j : Fin (k.val+1)) :
      (diagonalEntries j).card = diagonalNumbers[j.val]! :=
    diagonalEntries_card ⟨j.val, by have := j.isLt; have := k.isLt; omega⟩
  simp_rw [h]
  rw [show hexSides.card = 6 by decide, histogram_verified]
  fin_cases k <;> decide

/-- There is one mandatory copy per occupied type.  A vector is a multiset
    of n-k additional copies of the actual k types, indexed in lexicographic
    order.  When n<k the type is empty. -/
abbrev Copies (n k : Nat) : Type := if k ≤ n then Sym (Fin k) (n-k) else Empty

noncomputable instance (n k : Nat) : Fintype (Copies n k) := by
  unfold Copies
  split <;> infer_instance

private theorem copies_zero (k : Nat) :
    Fintype.card (Copies 0 k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst k
    simp [Copies]
  · simp [Copies, hk]

private theorem copies_no_slots (m : Nat) : Fintype.card (Copies (m+1) 0) = 0 := by
  simp [Copies]

theorem copies_card (n k : Nat) :
    Fintype.card (Copies (n+1) (k+1)) = n.choose k := by
  by_cases h : k ≤ n
  · have h₁ : k+1 ≤ n+1 := by omega
    have h₂ : k+1+(n+1-(k+1))-1 = n := by omega
    simp [Copies, h₁, Sym.card_sym_eq_choose, show k + (n-k) = n by omega, Nat.choose_symm h]
  · simp [Copies, Nat.not_le.mpr (show n+1 < k+1 by omega),
      Nat.choose_eq_zero_of_lt (by omega : n < k)]

/-- Actual finite red-rooted weighted supports: a polygon configuration and
    a multiset of extra copies distributed among its occupied blue types. -/
abbrev WeightedSupport (n : Nat) :=
  (k : Fin 10) × Shape k × Copies n k

theorem weightedSupport_card (n : Nat) :
    Fintype.card (WeightedSupport n) = redRooted n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod]
  simp_rw [shape_card]
  rw [histogram_verified]
  cases n with
  | zero =>
    simp_rw [copies_zero]
    unfold redRooted
    rw [histogram_verified]
    decide
  | succ m =>
    unfold redRooted
    rw [histogram_verified]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      copies_no_slots, copies_card, Finset.univ_unique, Fin.isValue,
      Fin.default_eq_zero, Finset.sum_singleton, mul_zero, zero_add]
    change _ = 78 * m.choose 0 + (534 * m.choose 1 + (1900 * m.choose 2 + (4050 * m.choose 3 + (5484 * m.choose 4 + (4778 * m.choose 5 + (2604 * m.choose 6 + (810 * m.choose 7 + (110 * m.choose 8 + 0))))))))
    rfl

/-- Read the extra copies as a multiset, with impossible sizes eliminated. -/
def extras {n k : Nat} (w : Copies n k) : Sym (Fin k) (n-k) := by
  by_cases h : k ≤ n
  · simpa [Copies, h] using w
  · have e : Empty := by simpa [Copies, h] using w
    exact e.elim

def multiplicity {n k : Nat} (w : Copies n k) (i : Fin k) : Nat :=
  1 + (extras w).toMultiset.count i

theorem multiplicity_pos {n k : Nat} (w : Copies n k) (i : Fin k) :
    0 < multiplicity w i := by unfold multiplicity; omega

theorem multiplicity_total {n k : Nat} (w : Copies n k) :
    ∑ i, multiplicity w i = n := by
  have hk : k ≤ n := by
    by_contra hn
    have e : Empty := by simpa [Copies, hn] using w
    exact e.elim
  have hc : ∑ i : Fin k, (extras w).toMultiset.count i = n-k := by
    rw [Multiset.sum_count_eq_card (by simp)]
    exact (extras w).prop
  simp only [multiplicity, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, hc]
  omega

theorem weightedSupport_irvine (n : Nat) :
    (2*n+6) * Nat.card (WeightedSupport n) = 6 * irvine n := by
  rw [Nat.card_eq_fintype_card, weightedSupport_card, redRooted_irvine]

end OMA.S_oeis_a006415.SixSlots

-- TreeBound.lean
namespace OMA.S_oeis_a006415.Audit
open Equiv
variable {n : ℕ}

noncomputable section
open Classical in
def vertices (r : Perm (Dart n)) : Finset (Dart n) :=
  Finset.univ.filter fun x => ∀ j : ℕ, x ≤ (r ^ j) x

def orbit (r : Perm (Dart n)) (x : Dart n) : Finset (Dart n) := by
  classical exact Finset.univ.filter (r.SameCycle x)

private theorem orbit_mem (r : Perm (Dart n)) (x y : Dart n) :
    y ∈ orbit r x ↔ r.SameCycle x y := by classical simp [orbit]

private theorem orbit_eq (r : Perm (Dart n)) {x y : Dart n} (h : r.SameCycle x y) :
    orbit r x = orbit r y := by
  ext z
  simp only [orbit_mem]
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

def represent (r : Perm (Dart n)) (x : Dart n) : (vertices r : Finset (Dart n)) := by
  classical
  have ne : (orbit r x).Nonempty := ⟨x,(orbit_mem r x x).2 .rfl⟩
  let m := (orbit r x).min' ne
  have hm : r.SameCycle x m := (orbit_mem r x m).1 (Finset.min'_mem _ _)
  refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro j
  exact Finset.min'_le _ _ ((orbit_mem r x _).2 (hm.pow_right (n:=j)))

private theorem represent_same (r : Perm (Dart n)) {x y : Dart n} (h : r.SameCycle x y) :
    represent r x = represent r y := by
  apply Subtype.ext
  have aux (s t : Finset (Dart n)) (eq : s=t) (hs : s.Nonempty) (ht : t.Nonempty) :
      s.min' hs = t.min' ht := by subst t; rfl
  exact aux _ _ (orbit_eq r h) ⟨x,(orbit_mem r _ _).2 .rfl⟩
    ⟨y,(orbit_mem r _ _).2 .rfl⟩

private theorem represent_surjective (r : Perm (Dart n)) :
    Function.Surjective (represent r) := by
  classical
  intro x
  refine ⟨x.val,Subtype.ext ?_⟩
  have minimal := (Finset.mem_filter.mp x.property).2
  have ne : (orbit r x.val).Nonempty := ⟨x.val,(orbit_mem r _ _).2 .rfl⟩
  change (orbit r x.val).min' ne = x.val
  apply le_antisymm (Finset.min'_le _ _ ((orbit_mem r _ _).2 .rfl))
  obtain ⟨j,eq⟩ := ((orbit_mem r _ _).1 (Finset.min'_mem _ ne)).exists_nat_pow_eq
  exact eq ▸ minimal j

def smallEnds (a : Perm (Dart n)) (T : Finset (Dart n)) :=
  T.filter fun z => z < a z

theorem twice_smallEnds (a : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z ∈ T ↔ a z ∈ T) : 2 * (smallEnds a T).card = T.card := by
  classical
  let P := smallEnds a T
  let Q := T.filter fun z => ¬ z < a z
  have eq : P.image a = Q := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨xt,xlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(pair x).1 xt,by simpa [inv] using not_lt_of_ge xlt.le⟩
    · intro hz
      obtain ⟨zt,zle⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_image.mpr ⟨a z,Finset.mem_filter.mpr ⟨(pair z).1 zt,?_⟩,inv z⟩
      rw [inv]
      exact lt_of_le_of_ne (le_of_not_gt zle) (free z)
  have card : P.card = Q.card := by
    rw [← eq,Finset.card_image_of_injective _ a.injective]
  have total : P.card + Q.card = T.card := Finset.card_filter_add_card_filter_not _
  change 2 * P.card = _
  omega

/-- Even with loops and parallel edges in the dart description, a connected
set of matched edges must have at least one fewer edge than rotation cycles. -/
theorem edge_lower_bound (r a : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z ∈ T ↔ a z ∈ T) (conn : connected r a T) :
    cycles r ≤ (smallEnds a T).card+1 := by
  classical
  let V := ↥(vertices r)
  let p : Dart n → V := represent r
  let E := (smallEnds a T).image fun z => s(p z,p (a z))
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have reachA (z : Dart n) (hz : z ∈ T) : G.Reachable (p z) (p (a z)) := by
    by_cases he : p z = p (a z)
    · rw [he]
    apply SimpleGraph.Adj.reachable
    apply (SimpleGraph.fromEdgeSet_adj _).mpr
    refine ⟨?_,he⟩
    by_cases zlt : z < a z
    · exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,zlt⟩,rfl⟩
    · have azlt := lt_of_le_of_ne (le_of_not_gt zlt) (free z)
      exact Finset.mem_image.mpr ⟨a z,Finset.mem_filter.mpr
        ⟨(pair z).1 hz,by simpa [inv] using azlt⟩,by simp [inv,Sym2.eq_swap]⟩
  have pre : G.Preconnected := by
    intro u v
    obtain ⟨x,rfl⟩ := represent_surjective r u
    obtain ⟨y,rfl⟩ := represent_surjective r v
    have path := conn x y
    change G.Reachable (p x) (p y)
    induction path with
    | refl => rfl
    | tail _ h ih =>
      rcases h with e | ⟨hz,e⟩
      · subst_vars
        have rep (z : Dart n) : p (r z) = p z := represent_same r Perm.SameCycle.rfl.apply_left
        simpa only [rep] using ih
      · subst_vars; exact ih.trans (reachA _ hz)
  have non : Nonempty V := ⟨p 0⟩
  have gv : G.Connected := ⟨pre⟩
  have bound := gv.card_vert_le_card_edgeSet_add_one
  have vc : Nat.card V = cycles r := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    rfl
  have ec : Nat.card G.edgeSet ≤ E.card := by
    have sub : G.edgeSet ⊆ (E : Set (Sym2 V)) := by
      change (SimpleGraph.fromEdgeSet _).edgeSet ⊆ _
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have inj := Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
    simpa [Nat.card_eq_fintype_card] using inj
  have eb : E.card ≤ (smallEnds a T).card := Finset.card_image_le
  omega


end
end OMA.S_oeis_a006415.Audit

-- GeometricTypes.lean
namespace OMA.S_oeis_a006415.SixSlots

/-- All admissible blue supports have at most three diagonals plus six sides. -/
theorem diagonal_length_bound :
    ((supports (edges.filter fun e => !boundary e)).all fun b => b.length ≤ 3) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem actual_diagonals :
    ∀ j : Fin 10, ∀ d : diagonalEntries j,
      d.val.2.toFinset.card = j ∧ Disjoint d.val.2.toFinset hexSides := by decide

def occupied {k : Fin 10} (s : Shape k) : Finset Edge :=
  s.2.1.val.2.toFinset ∪ s.2.2.val

theorem occupied_card {k : Fin 10} (s : Shape k) : (occupied s).card = k := by
  obtain ⟨j,d,b⟩ := s
  have hj : j.val < 10 := by have := j.isLt; have := k.isLt; omega
  obtain ⟨hd, hs⟩ := actual_diagonals ⟨j.val,hj⟩ d
  obtain ⟨hb, hc⟩ := Finset.mem_powersetCard.mp b.prop
  simp only [occupied, Finset.card_union_of_disjoint (hs.mono_right hb), hd, hc]
  have := j.isLt
  omega

private def edgeCode (e : Edge) : Nat := 6*e.1.val + e.2.val

private theorem edgeCode_injective : Function.Injective edgeCode := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change 6*a.val + b.val = 6*c.val + d.val at h
  have := b.isLt
  have := d.isLt
  congr 1 <;> apply Fin.ext <;> omega

/-- Identify the k multiplicity indices with the actual geometric blue types,
    in lexicographic order by their two gap indices. -/
def indexOccupied {k : Fin 10} (s : Shape k) : Fin k ≃ (occupied s) := by
  letI : LinearOrder Edge := LinearOrder.lift' edgeCode edgeCode_injective
  exact ((occupied s).orderIsoOfFin (occupied_card s)).toEquiv

def edgeMultiplicity {n : Nat} (w : WeightedSupport n) (e : occupied w.2.1) : Nat :=
  multiplicity w.2.2 ((indexOccupied w.2.1).symm e)

theorem edgeMultiplicity_pos {n : Nat} (w : WeightedSupport n) (e : occupied w.2.1) :
    0 < edgeMultiplicity w e := multiplicity_pos _ _

theorem edgeMultiplicity_total {n : Nat} (w : WeightedSupport n) :
    ∑ e, edgeMultiplicity w e = n := by
  rw [← (indexOccupied w.2.1).sum_comp]
  simpa [edgeMultiplicity] using multiplicity_total w.2.2




end OMA.S_oeis_a006415.SixSlots

-- TreeContour.lean
namespace OMA.S_oeis_a006415.Audit
open Equiv
variable {n : ℕ}

private theorem disconnect_cut (r a : Perm (Dart n)) (U : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (pair : ∀ z, z ∈ U ↔ a z ∈ U)
    (dis : ¬connected r a U) :
    ∃ S : Dart n → Prop, (∃ w, S w) ∧ (∃ w, ¬S w) ∧ Closed r S ∧
      ∀ z ∈ U, (S (a z) ↔ S z) := by
  classical
  unfold connected at dis
  push Not at dis
  obtain ⟨x,y,hxy⟩ := dis
  let S := fun z => Relation.ReflTransGen
    (fun u v : Dart n => r u = v ∨ (u ∈ U ∧ a u = v)) x z
  have step (z : Dart n) (hz : z ∈ U) (hs : S z) : S (a z) := hs.tail (.inr ⟨hz,rfl⟩)
  exact ⟨S,⟨x,.refl⟩,⟨y,hxy⟩,perm_closed r S (fun _ h => h.tail (.inl rfl)),
    fun z hz => ⟨fun hs => inv z ▸ step (a z) ((pair z).1 hz) hs,step z hz⟩⟩

private theorem no_cut_connected (r a : Perm (Dart n)) (T : Finset (Dart n))
    (conn : connected r a T) (S : Dart n → Prop) (hr : Closed r S)
    (htr : ∀ z ∈ T, S (a z) ↔ S z) (x y : Dart n) (hx : S x) : S y := by
  have path := conn x y
  induction path with
  | refl => exact hx
  | tail _ h ih =>
    rcases h with e | ⟨hz,e⟩
    · exact e ▸ (hr _).2 ih
    · exact e ▸ (htr _ hz).2 ih

/-- Every edge in a connected n-edge set on n+1 original rotation cycles is
a bridge, computed on the original labelled darts. -/
theorem erase_tree_edge_disconnected (r a : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z ∈ T ↔ a z ∈ T) (sz : T.card = 2*n) (vertices : cycles r = n+1)
    {x : Dart n} (hx : x ∈ T) :
    ¬connected r a ((T.erase x).erase (a x)) := by
  classical
  let U := (T.erase x).erase (a x)
  have mem (z : Dart n) : z ∈ U ↔ z ≠ a x ∧ z ≠ x ∧ z ∈ T := by simp [U]
  have pairU (z : Dart n) : z ∈ U ↔ a z ∈ U := by
    have azx : a z = x ↔ z = a x := by
      constructor
      · intro h; simpa [inv] using congrArg a h
      · rintro rfl; exact inv _
    simp only [mem,ne_eq,a.injective.eq_iff,azx,pair z]
    tauto
  have sz1 := Finset.card_erase_add_one hx
  have ax : a x ∈ T.erase x := Finset.mem_erase.mpr ⟨free x,(pair x).1 hx⟩
  have sz2 := Finset.card_erase_add_one ax
  have sU : U.card+2=T.card := by unfold U; omega
  intro conn
  have up := edge_lower_bound r a U inv free pairU conn
  have dn := twice_smallEnds a U inv free pairU
  omega

theorem tree_contour_full_cycle (r a b : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z) = z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z ∈ T ↔ a z ∈ T) (sz : T.card = 2*n) (vertices : cycles r = n+1)
    (conn : connected r a T) (hb : ∀ z, b z = if z ∈ T then a z else z) :
    ∀ x y, (r*b).SameCycle x y := by
  classical
  let c := r*b
  have bi (z : Dart n) : b (b z) = z := by
    by_cases hz : z ∈ T
    · simp [hb,hz,(pair z).1 hz,inv]
    · simp [hb,hz]
  have edge (x : Dart n) (hx : x ∈ T) : c.SameCycle x (a x) := by
    let U := (T.erase x).erase (a x)
    have mem (z : Dart n) : z ∈ U ↔ z ≠ a x ∧ z ≠ x ∧ z ∈ T := by simp [U]
    have axiff (z : Dart n) : a z = x ↔ z = a x := by
      constructor
      · intro h; simpa [inv] using congrArg a h
      · rintro rfl; exact inv _
    have pairU (z : Dart n) : z ∈ U ↔ a z ∈ U := by
      simp only [mem,ne_eq,a.injective.eq_iff,axiff,pair z]
      tauto
    have dc := erase_tree_edge_disconnected r a T inv free pair sz vertices hx
    obtain ⟨S,⟨w,hw⟩,⟨t,ht⟩,hr,hU⟩ := disconnect_cut r a U inv pairU dc
    have diff : ¬(S x ↔ S (a x)) := by
      intro eq
      apply ht
      apply no_cut_connected r a T conn S hr _ w t hw
      intro z hz
      by_cases ex : z=x
      · subst z; exact eq.symm
      by_cases ex' : z=a x
      · subst z; simpa [inv] using eq
      exact hU z ((mem z).2 ⟨ex',ex,hz⟩)
    have entry : S (c x) ↔ S (a x) := by simpa [c,Perm.mul_apply,hb,hx] using hr (a x)
    have exit_ : S (c (a x)) ↔ S x := by
      simpa [c,Perm.mul_apply,hb,(pair x).1 hx,inv] using hr x
    have rest (z : Dart n) (zx : z ≠ x) (za : z ≠ a x) : S (c z) ↔ S z := by
      by_cases hz : z ∈ T
      · have hzz := (hr (a z)).trans (hU z ((mem z).2 ⟨za,zx,hz⟩))
        simpa [c,Perm.mul_apply,hb,hz] using hzz
      · simpa [c,Perm.mul_apply,hb,hz] using hr z
    by_cases sx : S x
    · have sa : ¬S (a x) := fun h => diff (iff_of_true sx h)
      exact (sameCycle_of_arc c S (a x) x sa sx (exit_.2 sx)
        (fun z za zx => rest z zx za)).symm
    · have sa : S (a x) := by by_contra h; exact diff (iff_of_false sx h)
      exact sameCycle_of_arc c S x (a x) sx sa (entry.2 sa) rest
  have atb (z : Dart n) : c.SameCycle z (b z) := by
    by_cases hz : z ∈ T
    · simpa [hb,hz] using edge z hz
    · simpa [hb,hz] using (Perm.SameCycle.rfl (f:=c) (x:=z))
  have atr (z : Dart n) : c.SameCycle z (r z) := by
    have hh : c (b z) = r z := by simp [c,Perm.mul_apply,bi]
    rw [← hh]
    exact (atb z).apply_right
  intro x y
  have path := conn x y
  change c.SameCycle x y
  induction path with
  | refl => exact .rfl
  | tail _ h ih =>
    rcases h with e | ⟨hz,e⟩
    · exact e ▸ ih.trans (atr _)
    · exact e ▸ ih.trans (edge _ hz)

theorem valid_full_cycle {n : ℕ} (d : MapData n) (v : d.Valid) :
    let b := partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1
    ∀ x y, (d.rotation*b).SameCycle x y := by
  obtain ⟨hi,hf,hv,_,_,_,hp,hs,hc⟩ := v
  apply tree_contour_full_cycle d.rotation d.partner _ d.tree
  · intro z; exact congrArg (fun (p : Perm (Dart n)) => p z) hi
  · exact hf
  · exact hp
  · exact hs
  · exact hv
  · exact hc
  · intro z; rfl


end OMA.S_oeis_a006415.Audit

-- Enumerators.lean
namespace OMA.S_oeis_a006415.SixSlots

/- The red generator enumerates exactly all three-edge perfect matchings of
    the six labelled endpoints, as an equality of sets of edge sets. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem red_pairings_complete :
    (reds.map List.toFinset).toFinset =
    (edges.toFinset.powersetCard 3).filter (fun s => ∀ i : Slot,
      (s.filter fun e => e.1 = i ∨ e.2 = i).card = 1) := by decide

def diagonals : List Edge := edges.filter fun e => !boundary e

/- The support generator enumerates exactly the pairwise noncrossing subsets. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem diagonal_supports_complete :
    ((supports diagonals).map List.toFinset).toFinset =
      diagonals.toFinset.powerset.filter (fun s =>
        ∀ e ∈ s, ∀ f ∈ s, cross e f = false) := by decide

theorem duplicate_free : (reds.map List.toFinset).Nodup ∧
    ((supports diagonals).map List.toFinset).Nodup := by decide




end OMA.S_oeis_a006415.SixSlots

-- RootIndex.lean
namespace OMA.S_oeis_a006415.Audit
open Equiv
variable {N n : ℕ}

theorem root_index_of_full {c : Perm (Point N)} (pos : 0 < N)
    (full : ∀ x y, c.SameCycle x y) :
    ∃! e : Perm (Point N), e 0 = 0 ∧ ∀ z, e (c z) = finRotate _ (e z) := by
  classical
  have nonfixed (z : Point N) : c z ≠ z := by
    intro fix
    have allz (y : Point N) : z=y := (full z y).eq_of_left fix
    have eq : (0 : Point N) = Fin.last N := (allz 0).symm.trans (allz _)
    have := congrArg Fin.val eq
    simp at this
    omega
  have cyc : c.IsCycle := ⟨0,nonfixed _,fun y _ => full 0 y⟩
  have order : orderOf c = N+1 := by
    have supports : c.support = Finset.univ := by ext z; simp [Perm.mem_support,nonfixed z]
    rw [cyc.orderOf,supports,Finset.card_univ,Fintype.card_fin]
  let f : Point N → Point N := fun z => (c^z.val) 0
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨k,hk,eq⟩ := (full 0 y).exists_pow_eq'
    exact ⟨⟨k,order ▸ hk⟩,eq⟩
  let p : Perm (Point N) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
  have formula (z : Point N) : p z = (c^z.val) 0 := rfl
  have root : p 0 = 0 := by rw [formula]; rfl
  have succ (z : Point N) : p (finRotate _ z) = c (p z) := by
    rw [formula,formula,coe_finRotate]
    split
    · rename_i eq
      subst z
      have h := congrArg (fun (g : Perm (Point N)) => g 0) (pow_orderOf_eq_one c)
      rw [order,pow_succ',Perm.mul_apply] at h
      simpa using h.symm
    · simp [pow_succ',Perm.mul_apply]
  have ep (z : Point N) : p.symm (c z) = finRotate _ (p.symm z) := by
    apply p.injective
    simpa using (succ (p.symm z)).symm
  refine ⟨p.symm,⟨p.symm_apply_eq.mpr root.symm,ep⟩,?_⟩
  rintro t ⟨t0,ht⟩
  apply Equiv.ext
  intro z
  obtain ⟨k,rfl⟩ := (full 0 z).exists_nat_pow_eq
  induction k with
  | zero => simpa using t0.trans ((p.symm_apply_eq.mpr root.symm).symm)
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,ht,ep,ih]

/-- The unique root-preserving cyclic coordinates required by the canonical
diagram and the red-root enumeration. The data are the actual MapData.Valid
hypotheses, and the permutation acts on the project's own dart type. -/
theorem valid_root_index (d : MapData n) (v : d.Valid) :
    let b := partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1
    ∃! e : Perm (Dart n), e 0 = 0 ∧
      ∀ z, e ((d.rotation*b) z) = finRotate (2*(n+3)) (e z) := by
  exact root_index_of_full (N:=2*(n+2)+1) (by omega) (valid_full_cycle d v)

theorem valid_chord_connected (d : MapData n) (v : d.Valid) :
    let b := partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1
    ∃ e : Perm (Dart n), e 0 = 0 ∧
      (∀ z, e ((d.rotation*b) z) = finRotate _ (e z)) ∧
      ChordConnected (N:=2*(n+2)+1) (e.permCongr d.partner) := by
  let b := partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1
  obtain ⟨e,⟨root,es⟩,_⟩ := valid_root_index d v
  refine ⟨e,root,es,?_⟩
  have hb (z : Dart n) : b z = if z ∈ d.tree then d.partner z else z := rfl
  have invol (z : Dart n) : d.partner (d.partner z) = z :=
    congrArg (fun (p : Perm (Dart n)) => p z) v.1
  have bi (z : Dart n) : b (b z) = z := by
    by_cases hz : z ∈ d.tree
    · simp [hb,hz,(v.2.2.2.2.2.2.1 z).1 hz,invol]
    · simp [hb,hz]
  have col (z : Dart n) : b z = z ∨ b z = d.partner z := by
    by_cases hz : z ∈ d.tree <;> simp [hb,hz]
  apply (splitSafe_iff_chordConnected d.rotation d.partner b e (e.permCongr d.partner)
    (fun z => by simp) es v.2.2.2.2.1 bi col).1
  exact v.2.2.2.2.2.1



end OMA.S_oeis_a006415.Audit

-- GapExpansion.lean
namespace OMA.S_oeis_a006415.SixSlots

/-- First coordinate locates a gap and destination block, second locates a copy. -/
abbrev Event := Nat × Nat

def before (a b : Event) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

def alternates {α : Type} (lt : α → α → Prop) (e f : α × α) : Prop :=
  (lt e.1 f.1 ∧ lt f.1 e.2 ∧ lt e.2 f.2) ∨
  (lt f.1 e.1 ∧ lt e.1 f.2 ∧ lt f.2 e.2)

/-- Gaps are clockwise; among destinations the reverse clockwise order comes first. -/
def block (a b : Slot) : Nat := 6*a.val + ((a.val+6-b.val)%6)
def blocks (e : Edge) : Nat × Nat := (block e.1 e.2, block e.2 e.1)

def expand (e : Edge) (m : Nat) (i : Fin m) : Event × Event :=
  ((block e.1 e.2,i.val), (block e.2 e.1,m-1-i.val))

theorem block_source : ∀ a b : Slot, block a b / 6 = a.val := by decide
theorem block_order : ∀ e : Edge, e.1 < e.2 → (blocks e).1 < (blocks e).2 := by decide

private theorem block_geometry : ∀ e f : Edge, e.1 < e.2 → f.1 < f.2 → e ≠ f →
    (blocks e).1 ≠ (blocks f).1 ∧ (blocks e).1 ≠ (blocks f).2 ∧
    (blocks e).2 ≠ (blocks f).1 ∧ (blocks e).2 ≠ (blocks f).2 ∧
    ((( (blocks e).1 < (blocks f).1 ∧ (blocks f).1 < (blocks e).2 ∧ (blocks e).2 < (blocks f).2) ∨
     ( (blocks f).1 < (blocks e).1 ∧ (blocks e).1 < (blocks f).2 ∧ (blocks f).2 < (blocks e).2))
        ↔ (cross e f = true)) := by decide

/-- Distinct blue types cross after expansion exactly when their hexagon edges cross. -/
theorem expanded_cross_iff (e f : Edge) (he : e.1 < e.2) (hf : f.1 < f.2)
    (hne : e ≠ f) {m n : Nat} (i : Fin m) (j : Fin n) :
    alternates before (expand e m i) (expand f n j) ↔ cross e f = true := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := block_geometry e f he hf hne
  unfold blocks at h₁ h₂ h₃ h₄ h₅
  simp only [alternates, before, expand, h₁, h₂, h₄, Ne.symm h₁,
    Ne.symm h₃, Ne.symm h₄, false_and, or_false]
  exact h₅

/-- Copies of one type are paired in reverse order at their second gap. -/
theorem expanded_parallel (e : Edge) (he : e.1 < e.2) (m : Nat) (i j : Fin m) :
    ¬alternates before (expand e m i) (expand e m j) := by
  have h : block e.1 e.2 < block e.2 e.1 := block_order e he
  have hi := i.isLt
  have hj := j.isLt
  simp only [alternates, before, expand]
  omega

/-- Projecting the two generated events returns exactly their geometric type and index. -/
theorem compress_expand (e : Edge) (m : Nat) (i : Fin m) :
    (((expand e m i).1.1 / 6, (expand e m i).2.1 / 6), (expand e m i).1.2) =
    ((e.1.val, e.2.val), i.val) := by simp [expand, block_source]

/-- Rotating the starting gap to the origin puts both local endpoints before
    both outside partners.  If the outside partners occur in this order,
    noncrossing forces the two local endpoints to occur in the reverse order. -/
theorem local_order_forced {a b c d : Nat} (hab : a ≠ b)
    (had : a < d) (hbc : b < c) (hcd : c < d)
    (nc : ¬ alternates (· < ·) (a,c) (b,d)) : b < a := by
  simp only [alternates] at nc
  omega

/-- Two groups in the same two gaps necessarily pair in reverse order. -/
theorem parallel_order_forced {a b c d : Nat} (hab : a < b)
    (hbc : b < c) (hbd : b < d) (hcd : c ≠ d)
    (nc : ¬ alternates (· < ·) (a,c) (b,d)) : d < c := by
  simp only [alternates] at nc
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem diagonal_rules : ∀ j : Fin 10, ∀ d : diagonalEntries j,
    ∀ e : d.val.2.toFinset, e.val.1 < e.val.2 ∧
      ∀ f : d.val.2.toFinset, cross e f = false := by decide

private theorem side_rules : ∀ e : hexSides,
    e.val.1 < e.val.2 ∧ ∀ f : Edge, f.1 < f.2 →
      cross e f = false ∧ cross f e = false := by decide

theorem occupied_rules {k : Fin 10} (s : Shape k) :
    (∀ e ∈ occupied s, e.1 < e.2) ∧
    (∀ e ∈ occupied s, ∀ f ∈ occupied s, cross e f = false) := by
  obtain ⟨j,d,b⟩ := s
  have hj : j.val < 10 := by have := j.isLt; have := k.isLt; omega
  have h := diagonal_rules ⟨j.val,hj⟩ d
  have hs := (Finset.mem_powersetCard.mp b.prop).1
  have ordered (e : Edge) (he : e ∈ d.val.2.toFinset ∪ b.val) : e.1 < e.2 := by
    rcases Finset.mem_union.mp he with he | he
    · exact (h ⟨e,he⟩).1
    · exact (side_rules ⟨e,hs he⟩).1
  refine ⟨ordered,?_⟩
  intro e he f hf
  have oe := ordered e he
  have of_ := ordered f hf
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp hf with hf | hf
    · exact (h ⟨e,he⟩).2 ⟨f,hf⟩
    · exact ((side_rules ⟨f,hs hf⟩).2 e oe).2
  · exact ((side_rules ⟨e,hs he⟩).2 f of_).1

abbrev CopyOf {n : Nat} (w : WeightedSupport n) :=
  (e : occupied w.2.1) × Fin (edgeMultiplicity w e)

def expandedPair {n : Nat} (w : WeightedSupport n) (p : CopyOf w) : Event × Event :=
  expand p.1.val (edgeMultiplicity w p.1) p.2

theorem all_expanded_noncrossing {n : Nat} (w : WeightedSupport n) (p q : CopyOf w) :
    ¬ alternates before (expandedPair w p) (expandedPair w q) := by
  obtain ⟨e,i⟩ := p
  obtain ⟨f,j⟩ := q
  obtain ⟨ho, hn⟩ := occupied_rules w.2.1
  by_cases h : e = f
  · subst f
    exact expanded_parallel e.val (ho _ e.prop) _ i j
  · have hv : e.val ≠ f.val := fun he => h (Subtype.ext he)
    intro hc
    have hcross := (expanded_cross_iff _ _ (ho _ e.prop) (ho _ f.prop) hv i j).mp hc
    simp [hn _ e.prop _ f.prop] at hcross

theorem copy_count {n : Nat} (w : WeightedSupport n) : Fintype.card (CopyOf w) = n := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using edgeMultiplicity_total w

end OMA.S_oeis_a006415.SixSlots

-- PackageShape.lean
namespace OMA.S_oeis_a006415.SixSlots

private theorem edges_complete :
    ∀ e : Edge, e.1 < e.2 → e ∉ hexSides → e ∈ diagonals := by decide
private theorem diag_nodup : ∀ l ∈ supports diagonals, l.Nodup := by decide

/-- Recover an actual Shape from an admissible red template, actual polygon
    edges, and the compressed connectivity condition on its diagonal part. -/
theorem shape_of_diagonal (r : List Edge) (R : Finset Edge)
    (rt : r ∈ torusReds) (ord : ∀ e ∈ R, e.1 < e.2)
    (nc : ∀ e ∈ R, ∀ f ∈ R, cross e f = false)
    (connect : ∀ l : List Edge, l.toFinset = R \ hexSides → joined r l = true) :
    ∃ (k : Fin 10) (s : Shape k), occupied s = R ∧ s.2.1.val.1 = r := by
  classical
  let D := R \ hexSides
  let S := R ∩ hexSides
  have hdR : D ⊆ R := Finset.sdiff_subset
  have hsH : S ⊆ hexSides := Finset.inter_subset_right
  have hun : D ∪ S = R := by ext e; simp [D,S]; tauto
  have hdis : Disjoint D S := by
    rw [Finset.disjoint_left]
    intro e he ht
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp ht).2
  have hcard : D.card + S.card = R.card := by rw [← Finset.card_union_of_disjoint hdis,hun]
  have hh : D ∈ ((supports diagonals).map List.toFinset).toFinset := by
    rw [diagonal_supports_complete,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro e he
      exact List.mem_toFinset.mpr (edges_complete e (ord e (hdR he)) (Finset.mem_sdiff.mp he).2)
    · exact fun e he f hf => nc e (hdR he) f (hdR hf)
  obtain ⟨l,hl,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
  have hlen : l.length = D.card := by
    rw [← he,List.toFinset_card_of_nodup (diag_nodup _ hl)]
  have hlen3 : l.length ≤ 3 := by
    exact of_decide_eq_true ((List.all_eq_true.mp diagonal_length_bound) l hl)
  have hs6 : S.card ≤ 6 := by
    have temp := Finset.card_le_card hsH
    rwa [show hexSides.card = 6 by decide] at temp
  have hk : R.card < 10 := by omega
  let k : Fin 10 := ⟨R.card,hk⟩
  let j : Fin (k.val+1) := ⟨l.length,by dsimp [k]; omega⟩
  have hd : (r,l) ∈ diagonalEntries j.val := by
    simp only [diagonalEntries,List.mem_toFinset,List.mem_flatMap,List.mem_map,
      List.mem_filter,Bool.and_eq_true,beq_iff_eq]
    exact ⟨r,rt,l,⟨hl,rfl,connect l he⟩,rfl⟩
  have hs : S ∈ hexSides.powersetCard (k.val-j.val) := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨hsH,by dsimp [k,j]; omega⟩
  let s : Shape k := ⟨j,⟨(r,l),hd⟩,⟨S,hs⟩⟩
  refine ⟨k,s,?_,rfl⟩
  change l.toFinset ∪ S = R
  rw [he,hun]

end OMA.S_oeis_a006415.SixSlots

-- RedRepresentative.lean
namespace OMA.S_oeis_a006415.SixSlots

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem representative_of_perm : ∀ p : Equiv.Perm Slot,
    (∀ i, p (p i) = i ∧ p i ≠ i) →
    ∃! r : reds.toFinset, ∀ i, pairMate r.val i = p i := by
  unfold ExistsUnique
  decide

theorem representative_of_mate (f : Slot → Slot) (inv : Function.Involutive f)
    (fixedFree : ∀ i, f i ≠ i) : ∃! r : reds.toFinset, ∀ i, pairMate r.val i = f i := by
  let p : Equiv.Perm Slot := ⟨f,f,inv,inv⟩
  exact representative_of_perm p (fun i => ⟨inv i, fixedFree i⟩)

end OMA.S_oeis_a006415.SixSlots

-- BlueTree.lean
namespace OMA.S_oeis_a006415.Audit
open Equiv
variable {n N : ℕ}

def BluePlanar (a : Perm (Dart n)) (T : Finset (Dart n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ¬ Alternates x.val (a x).val y.val (a y).val

theorem alternates_swap_left {p q u v : ℕ} (h : Alternates p q u v) :
    Alternates q p u v := by
  have flip (z : ℕ) : Between q p z ↔ Between p q z := or_comm
  refine ⟨(flip u).trans (h.1.trans (not_congr (flip v)).symm),?_,?_⟩
  · exact fun hq hp => h.2.mp hp hq
  · exact fun np => Classical.byContradiction (fun nq => np (h.2.mpr nq))

private theorem val_distinct {x y : Dart n} (h : x ≠ y) : x.val ≠ y.val :=
  fun eq => h (Fin.ext eq)

private def sector (x x' z : Point N) : Prop := x.val < z.val ∧ z.val ≤ x'.val

private theorem sector_boundary (x y : Point N) (lt : x < y) :
    ¬ sector x y x ∧ sector x y y ∧ sector x y (finRotate _ x) ∧
    ¬ sector x y (finRotate _ y) ∧ ∀ z, z≠x → z≠y →
    (sector x y (finRotate _ z) ↔ sector x y z) := by
  have xy : x.val < y.val := lt
  have ne : x≠Fin.last N := by intro e; have := congrArg Fin.val e; simp at this; omega
  unfold sector
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [coe_finRotate_of_ne_last ne]; omega
  · rw [coe_finRotate]; split <;> omega
  · intro z hn hm
    have n1 : z.val ≠ x.val := fun e => hn (Fin.ext e)
    have n2 : z.val ≠ y.val := fun e => hm (Fin.ext e)
    rw [coe_finRotate]; split
    · rename_i e; have := congrArg Fin.val e; simp at this; omega
    · omega

private theorem stable_other {a : Perm (Dart n)} {T : Finset (Dart n)}
    (ai : ∀ z, a (a z)=z) (plan : BluePlanar a T) {x z : Dart n}
    (xt : x∈T) (zt : z∈T) (lt : x<a x) (ne : z≠x) (na : z≠a x) :
    sector (N:=2*(n+2)+1) x (a x) z ↔ sector x (a x) (a z) := by
  have nc := plan x xt z zt
  have azne : a z ≠ x := by intro eq; exact na (by simpa [ai] using congrArg a eq)
  have azna : a z ≠ a x := fun e => ne (a.injective e)
  have h1 := val_distinct ne
  have h2 := val_distinct na
  have h3 := val_distinct azne
  have h4 := val_distinct azna
  have hlt : x.val < (a x).val := lt
  unfold sector Alternates Between at *
  omega

private theorem sector_rotation {a b : Perm (Dart n)} {T : Finset (Dart n)}
    (ai : ∀ z, a (a z)=z) (pair : ∀ z, z∈T ↔ a z∈T)
    (hb : ∀z, b z = if z∈T then a z else z) (plan : BluePlanar a T)
    {x : Dart n} (xt : x∈T) (lt : x<a x) :
    Closed (finRotate (2*(n+3))*b) (sector (N:=2*(n+2)+1) x (a x)) := by
  obtain ⟨sx,sy,scx,scy,st⟩ := sector_boundary (N:=2*(n+2)+1) x (a x) lt
  intro z
  rw [Perm.mul_apply]
  by_cases eq : z=x
  · subst z; rw [hb,if_pos xt]; exact iff_of_false scy sx
  by_cases eq' : z=a x
  · subst z; rw [hb,if_pos ((pair x).1 xt),ai]; exact iff_of_true scx sy
  by_cases zt : z∈T
  · rw [hb,if_pos zt]
    have na : a z≠x := by intro e; exact eq' (by simpa [ai] using congrArg a e)
    exact (st (a z) na (fun h => eq (a.injective h))).trans
      (stable_other ai plan xt zt lt eq eq').symm
  · rw [hb,if_neg zt]; exact st z eq eq'

private theorem rep_orbit (r : Perm (Dart n)) (x : Dart n) :
    r.SameCycle x (represent r x).val := by
  classical
  have mem : x ∈ orbit r x := by simpa [orbit] using (Perm.SameCycle.rfl (f:=r) (x:=x))
  have m := (orbit r x).min'_mem ⟨x,mem⟩
  change r.SameCycle x ((orbit r x).min' ⟨x,mem⟩)
  simpa only [orbit,Finset.mem_filter,Finset.mem_univ,true_and] using m

private theorem follows {r : Perm (Dart n)} {S : Dart n → Prop} (hs : Closed r S)
    {x y : Dart n} (h : r.SameCycle x y) : S x ↔ S y := by
  obtain ⟨j,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',Perm.mul_apply,hs]; exact ih

theorem contour_tree_connected (a b : Perm (Dart n)) (T : Finset (Dart n))
    (ai : ∀ z, a (a z)=z) (pair : ∀ z, z∈T ↔ a z∈T)
    (hb : ∀z, b z = if z∈T then a z else z) :
    connected (finRotate (2*(n+3))*b) a T := by
  let c := finRotate (2*(n+3))
  let r := c*b
  have bi (z : Dart n) : b (b z)=z := by
    by_cases hz : z ∈ T
    · simp [hb,hz,(pair z).1 hz,ai]
    · simp [hb,hz]
  let step := fun x y : Dart n => r x = y ∨ x∈T ∧ a x=y
  have cb (x : Dart n) : Relation.ReflTransGen step x (c x) := by
    have toB : Relation.ReflTransGen step x (b x) := by
      by_cases hz : x∈T
      · rw [hb,if_pos hz]; exact .single (.inr ⟨hz,rfl⟩)
      · rw [hb,if_neg hz]
    exact toB.tail (.inl (by simp [r,Perm.mul_apply,bi]))
  intro x y
  have rotcycle : c.IsCycle := isCycle_finRotate_of_le (by omega)
  have rotfree (z : Dart n) : c z ≠ z := by
    have pos : 0 < 2*(n+2)+1 := by omega
    change finRotate ((2*(n+2)+1)+1) z ≠ z
    intro eq
    have hv := congrArg Fin.val eq
    rw [coe_finRotate] at hv
    split at hv
    · rename_i e; subst z; simp at hv
    · omega
  obtain ⟨j,rfl⟩ := (rotcycle.sameCycle (rotfree x) (rotfree y)).exists_nat_pow_eq
  change Relation.ReflTransGen step x ((c^j) x)
  induction j with
  | zero => exact .refl
  | succ j ih => rw [pow_succ',Perm.mul_apply]; exact ih.trans (cb _)

theorem planar_blue_vertex_count (a b : Perm (Dart n)) (T : Finset (Dart n))
    (ai : ∀ z, a (a z)=z) (free : ∀z, a z≠z) (pair : ∀ z, z∈T ↔ a z∈T)
    (hb : ∀z, b z = if z∈T then a z else z) (plan : BluePlanar a T) :
    cycles (finRotate (2*(n+3))*b) = (smallEnds a T).card+1 := by
  classical
  let r := finRotate (2*(n+3))*b
  let E := ↥(smallEnds a T)
  let f : Option E → ↥(vertices r) := fun t => match t with
    | none => represent r 0
    | some e => represent r (a e.val)
  have pick (e : E) (z : Dart n) (large : (a e.val).val < z.val ∨ z.val=0) :
      represent r (a e.val) ≠ represent r z := by
    obtain ⟨xt,lt⟩ := Finset.mem_filter.mp e.property
    have hr := sector_rotation ai pair hb plan xt lt
    intro eq
    have cy : r.SameCycle (a e.val) z :=
      (rep_orbit r (a e.val)).trans (by rw [eq]; exact (rep_orbit r z).symm)
    have hz := (follows hr cy).1 ⟨lt,le_rfl⟩
    unfold sector at hz
    omega
  have inj : Function.Injective f := by
    intro p q eq
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some e => exact ((pick e 0 (.inr rfl)) eq.symm).elim
    | some e =>
      cases q with
      | none => exact ((pick e 0 (.inr rfl)) eq).elim
      | some d =>
        rcases lt_trichotomy (a e.val).val (a d.val).val with lt | val | gt
        · exact (pick e (a d.val) (.inl lt) eq).elim
        · rw [show e=d from Subtype.ext (a.injective (Fin.ext val))]
        · exact (pick d (a e.val) (.inl gt) eq.symm).elim
  have bnd := Fintype.card_le_of_injective f inj
  have lo : (smallEnds a T).card + 1 ≤ cycles r := by
    change Fintype.card (Option ↥(smallEnds a T)) ≤ Fintype.card ↥(vertices r) at bnd
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe] at bnd
    exact bnd
  exact le_antisymm (edge_lower_bound r a T ai free pair (contour_tree_connected a b T ai pair hb)) lo

/-- A genuinely spanning labelled tree supplies an oriented Boolean cut for
each of its edges. All other blue edges preserve that cut. -/
theorem tree_edge_side (r a : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z)=z) (free : ∀ z, a z ≠ z)
    (pair : ∀ z, z∈T ↔ a z∈T) (sz : T.card=2*n) (v : cycles r=n+1)
    (conn : connected r a T) {x : Dart n} (xt : x∈T) :
    ∃ S : Dart n → Prop, ¬S x ∧ S (a x) ∧ Closed r S ∧
      ∀ z ∈ T, z ≠ x → z ≠ a x → (S (a z) ↔ S z) := by
  classical
  let U := (T.erase x).erase (a x)
  have dis : ¬connected r a U := erase_tree_edge_disconnected r a T inv free pair sz v xt
  unfold connected at dis
  push Not at dis
  obtain ⟨w,t,fail⟩ := dis
  let S := fun z => Relation.ReflTransGen
    (fun u v : Dart n => r u = v ∨ (u ∈ U ∧ a u = v)) w z
  have hr : Closed r S := perm_closed r S (fun z h => h.tail (.inl rfl))
  have rest (z : Dart n) (zt : z∈T) (zx : z≠x) (za : z≠a x) : S (a z) ↔ S z := by
    have zz : z∈U := by simp [U,zt,zx,za]
    have na : a z≠x := fun eq => za (by simpa [inv] using congrArg a eq)
    have nt : a z≠a x := fun eq => zx (a.injective eq)
    have az : a z∈U := by simp [U,(pair z).1 zt,na,nt]
    exact ⟨fun h => inv z ▸ h.tail (.inr ⟨az,rfl⟩), fun h => h.tail (.inr ⟨zz,rfl⟩)⟩
  have diff : ¬(S x ↔ S (a x)) := by
    intro eq
    have stable (z : Dart n) (zt : z∈T) : S (a z) ↔ S z := by
      by_cases zx : z=x
      · subst z; exact eq.symm
      by_cases za : z=a x
      · subst z; simpa [inv] using eq
      exact rest _ zt zx za
    apply fail
    have path := conn w t
    change S t
    clear fail
    induction path with
    | refl => exact .refl
    | tail _ h ih =>
      rcases h with e | ⟨hz,e⟩
      · exact e ▸ (hr _).2 ih
      · exact e ▸ (stable _ hz).2 ih
  by_cases sx : S x
  · have na : ¬ S (a x) := fun h => diff (iff_of_true sx h)
    exact ⟨fun z => ¬S z,fun h => h sx,na,fun z => not_congr (hr z),
      fun z zt zx za => not_congr (rest z zt zx za)⟩
  · have sa : S (a x) := by by_contra h; exact diff (iff_of_false sx h)
    exact ⟨S,sx,sa,hr,rest⟩

/-- In any indexing reading the genuine tree contour in order, all of its
blue chords are noninterleaving, including at a shared vertex of the map. -/
theorem tree_blue_noncrossing (r a b : Perm (Dart n)) (T : Finset (Dart n))
    (inv : ∀ z, a (a z)=z) (free : ∀ z, a z ≠ z) (pair : ∀ z, z∈T ↔ a z∈T)
    (sz : T.card=2*n) (v : cycles r=n+1) (conn : connected r a T)
    (hb : ∀ z, b z = if z∈T then a z else z) (e : Perm (Dart n))
    (idx : ∀ z, e ((r*b) z) = finRotate _ (e z)) :
    ∀ x ∈ T, ∀ y ∈ T, ¬ Alternates (e x).val (e (a x)).val (e y).val (e (a y)).val := by
  classical
  let c := r*b
  have full := tree_contour_full_cycle r a b T inv free pair sz v conn hb
  have asc (x : Dart n) (xt : x∈T) (lt : e x < e (a x)) (y : Dart n) (yt : y∈T) :
      ¬ Alternates (e x).val (e (a x)).val (e y).val (e (a y)).val := by
    obtain ⟨S,sx,sa,hr,rest⟩ := tree_edge_side r a T inv free pair sz v conn xt
    let J := fun z => sector (N:=2*(n+2)+1) (e x) (e (a x)) (e z)
    obtain ⟨jx,ja,jcx,jca,jrest⟩ := sector_boundary (N:=2*(n+2)+1) (e x) (e (a x)) lt
    let M := fun z => (S z ↔ J z)
    have cm : Closed c M := by
      intro z
      by_cases zx : z=x
      · subst z
        have sc : S (c x) := by simpa [c,Perm.mul_apply,hb,xt] using (hr (a x)).2 sa
        have jc : J (c x) := by change sector _ _ (e ((r*b) x)); rw [idx]; exact jcx
        exact iff_of_true (iff_of_true sc jc) (iff_of_false sx jx)
      by_cases za : z=a x
      · subst z
        have sc : ¬S (c (a x)) := by
          simpa [c,Perm.mul_apply,hb,(pair x).1 xt,inv] using (fun h => sx ((hr x).1 h))
        have jc : ¬ J (c (a x)) := by
          change ¬ sector _ _ (e ((r*b) (a x))); rw [idx]; exact jca
        exact iff_of_true (iff_of_false sc jc) (iff_of_true sa ja)
      have sc : S (c z) ↔ S z := by
        by_cases zt : z∈T
        · simpa [c,Perm.mul_apply,hb,zt] using (hr (a z)).trans (rest z zt zx za)
        · simpa [c,Perm.mul_apply,hb,zt] using hr z
      have jc : J (c z) ↔ J z := by
        change sector _ _ (e ((r*b) z)) ↔ _
        rw [idx]
        exact jrest _ (fun eq => zx (e.injective eq)) (fun eq => za (e.injective eq))
      exact iff_congr sc jc
    have eq (z : Dart n) : S z ↔ J z := (follows cm (full x z)).1 (iff_of_false sx jx)
    by_cases yx : y=x
    · subst y; simp [Alternates,Between]
    by_cases ya : y=a x
    · subst y; simp [Alternates,Between,inv]
    have st := ((eq y).symm.trans (rest y yt yx ya).symm).trans (eq (a y))
    have ne (i j : Dart n) (h : i≠j) : (e i).val ≠ (e j).val := val_distinct (fun q => h (e.injective q))
    have h1 := ne y x yx
    have h2 := ne y (a x) ya
    have h3 := ne (a y) x (fun q => ya (by simpa [inv] using congrArg a q))
    have h4 := ne (a y) (a x) (fun q => yx (a.injective q))
    have hlt : (e x).val < (e (a x)).val := lt
    unfold J sector at st
    unfold Alternates Between
    omega
  intro x xt y yt
  rcases lt_trichotomy (e x) (e (a x)) with lt | eq | gt
  · exact asc x xt lt y yt
  · exact (free x (e.injective eq).symm).elim
  · have swap := asc (a x) ((pair x).1 xt) (by simpa [inv] using gt) y yt
    rw [inv] at swap
    exact fun h => swap (alternates_swap_left h)

theorem valid_blue_planar (d : MapData n) (v : d.Valid) (e : Perm (Dart n))
    (idx : ∀ z, e ((d.rotation * partialPartner d.partner d.tree v.1 v.2.2.2.2.2.2.1) z)
      = finRotate _ (e z)) :
    BluePlanar (e.permCongr d.partner) (d.tree.image e) := by
  have h := tree_blue_noncrossing d.rotation d.partner _ d.tree
    (fun z => congrArg (fun (p : Perm (Dart n)) => p z) v.1) v.2.1
    v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.1 v.2.2.1 v.2.2.2.2.2.2.2.2
    (fun z => rfl) e idx
  intro u um w wm
  obtain ⟨x,xt,rfl⟩ := Finset.mem_image.mp um
  obtain ⟨y,yt,rfl⟩ := Finset.mem_image.mp wm
  simpa using h x xt y yt



end OMA.S_oeis_a006415.Audit

-- Canonical.lean
namespace OMA.S_oeis_a006415.ChordProof
open Equiv Equiv.Perm

abbrev clockwise (n : ℕ) : Perm (Dart n) := finRotate (2*(n+3))

def flipBlue {n : ℕ} (d : ValidMaps n) : Perm (Dart n) :=
  Audit.partialPartner d.val.partner d.val.tree d.property.1 d.property.2.2.2.2.2.2.1

def contour {n : ℕ} (d : ValidMaps n) : Perm (Dart n) := d.val.rotation * flipBlue d

private theorem partial_square {n : ℕ} (a : Perm (Dart n)) (t : Finset (Dart n))
    (ha : a*a = 1) (ht : ∀ z, z ∈ t ↔ a z ∈ t) :
    Audit.partialPartner a t ha ht * Audit.partialPartner a t ha ht = 1 := by
  apply Equiv.ext
  intro z
  have hz : a (a z) = z := congrArg (fun (s : Perm (Dart n)) => s z) ha
  change (if (if z ∈ t then a z else z) ∈ t then a (if z ∈ t then a z else z)
          else (if z ∈ t then a z else z)) = z
  by_cases h : z ∈ t
  · simp [h, (ht _).1 h, hz]
  · simp [h]

private theorem flipBlue_relabel {n : ℕ} (g : RootGroup n) (d : ValidMaps n) :
    flipBlue (g • d) = g.val * flipBlue d * g.val⁻¹ := by
  apply Equiv.ext
  intro z
  obtain ⟨z, rfl⟩ := g.val.surjective z
  change (if g.val z ∈ d.val.tree.map g.val.toEmbedding then (g.val * d.val.partner * g.val⁻¹) (g.val z)
          else g.val z) = (g.val * flipBlue d * g.val⁻¹) (g.val z)
  simp [mul_apply]
  change (if z ∈ d.val.tree then g.val (d.val.partner z) else g.val z) =
      g.val (if z ∈ d.val.tree then d.val.partner z else z)
  split <;> rfl

theorem contour_relabel {n : ℕ} (g : RootGroup n) (d : ValidMaps n) :
    contour (g • d) = g.val * contour d * g.val⁻¹ := by
  unfold contour
  rw [flipBlue_relabel]
  change (g.val*d.val.rotation*g.val⁻¹) * (g.val*flipBlue d*g.val⁻¹) = _
  group

abbrev Canonical (n : ℕ) := {d : RedLabelled n // contour d.val = clockwise n}

private theorem rotation_root_rigid {n : ℕ} (g : RootGroup n)
    (h : g.val * clockwise n * g.val⁻¹ = clockwise n) : g = 1 := by
  have hm : ∀ z, clockwise n z ≠ z := by
    intro z
    apply mem_support.mp
    rw [support_finRotate_of_le (by omega : 2 ≤ 2*(n+3))]
    exact Finset.mem_univ _
  have hp (k : ℕ) : g.val * (clockwise n)^k * g.val⁻¹ = (clockwise n)^k := by
    rw [← conj_pow, h]
  apply Subtype.ext
  apply Equiv.ext
  intro z
  obtain ⟨k, hk⟩ := (isCycle_finRotate_of_le (by omega : 2 ≤ 2*(n+3))).exists_pow_eq (hm 0) (hm z)
  change g.val z = z
  have hg : g.val 0 = 0 := g.property
  have hi : g.val⁻¹ 0 = 0 := g.val.injective (by simp [hg])
  have key := congrArg (fun (p : Perm (Dart n)) => p 0) (hp k)
  simpa only [mul_apply, hi, hk] using key

/-- A tree-contour numbering fixes the root and takes every contour step to the
cyclic successor. This is the only input to quotient normalization. -/
def HasRootedNumbering {n : ℕ} (d : RedLabelled n) : Prop :=
  ∃ g : RootGroup n, ∀ z, g.val (contour d.val z) = clockwise n (g.val z)

private theorem canonical_injective (n : ℕ) :
    Function.Injective (fun x : Canonical n => (Quotient.mk'' x.val : RedRootedClasses n)) := by
  intro x y he
  obtain ⟨g, hg⟩ := Quotient.exact' he
  have hh : g • y.val.val = x.val.val := congrArg Subtype.val hg
  have hc := contour_relabel g y.val.val
  rw [hh, x.property, y.property] at hc
  have eg := rotation_root_rigid g hc.symm
  subst g
  apply Subtype.ext
  simpa using hg.symm

noncomputable def redClassEquivCanonical (n : ℕ) (number : ∀ d : RedLabelled n, HasRootedNumbering d) :
    RedRootedClasses n ≃ Canonical n :=
  (Equiv.ofBijective _ ⟨canonical_injective n, by
    intro q
    induction q using Quotient.inductionOn' with
    | _ d =>
      obtain ⟨g, hg⟩ := number d
      have hc : contour (g • d.val) = clockwise n := by
        rw [contour_relabel]
        apply Equiv.ext
        intro z
        obtain ⟨z,rfl⟩ := g.val.surjective z
        simpa [mul_apply] using hg z
      refine ⟨⟨g • d, hc⟩, Quotient.sound' ?_⟩
      exact ⟨g,rfl⟩⟩).symm

/-- Colored pairings on canonically numbered positions. Supplying an edge
involution and an invariant blue-dart set determines the rotation. -/
structure ColoredPairing (n : ℕ) where
  partner : Perm (Dart n)
  blue : Finset (Dart n)
  invol : partner * partner = 1
  stable : ∀ z, z ∈ blue ↔ partner z ∈ blue

def ColoredPairing.decode {n : ℕ} (p : ColoredPairing n) : MapData n :=
  ⟨clockwise n * Audit.partialPartner p.partner p.blue p.invol p.stable, p.partner, p.blue⟩

abbrev RedDiagrams (n : ℕ) := {p : ColoredPairing n // p.decode.Valid ∧ (0 : Dart n) ∉ p.blue}

private def encode {n : ℕ} (d : Canonical n) : ColoredPairing n :=
  ⟨d.val.val.val.partner, d.val.val.val.tree, d.val.val.property.1, d.val.val.property.2.2.2.2.2.2.1⟩

private theorem decode_encode {n : ℕ} (d : Canonical n) : (encode d).decode = d.val.val.val := by
  have hc := d.property
  have hb : flipBlue d.val.val * flipBlue d.val.val = 1 := partial_square _ _ _ _
  have hr : clockwise n * flipBlue d.val.val = d.val.val.val.rotation := by
    calc
      _ = contour d.val.val * flipBlue d.val.val := congrArg (· * flipBlue d.val.val) hc.symm
      _ = _ := by rw [contour, mul_assoc, hb, mul_one]
  cases d with
  | mk d hc =>
    rcases d with ⟨⟨⟨r,a,t⟩,hv⟩,hred⟩
    exact congrArg (fun r' => MapData.mk r' a t) hr

def canonicalEquivDiagram (n : ℕ) : Canonical n ≃ RedDiagrams n where
  toFun d := ⟨encode d, (decode_encode d) ▸ d.val.val.property, d.val.property⟩
  invFun p := ⟨⟨⟨p.val.decode, p.property.1⟩,p.property.2⟩,by
    let b := Audit.partialPartner p.val.partner p.val.blue p.val.invol p.val.stable
    change clockwise n * b * b = clockwise n
    rw [mul_assoc, show b*b = 1 from partial_square _ _ _ _, mul_one]⟩
  left_inv d := Subtype.ext (Subtype.ext (Subtype.ext (decode_encode d)))
  right_inv p := by cases p with | mk p hp => cases p; rfl

theorem valid_hasRootedNumbering {n : ℕ} (d : RedLabelled n) : HasRootedNumbering d := by
  obtain ⟨e, ⟨h0,he⟩, _⟩ := Audit.valid_root_index d.val.val d.val.property
  exact ⟨⟨e,h0⟩,he⟩

noncomputable def redClassEquivDiagram (n : ℕ) :
    RedRootedClasses n ≃ RedDiagrams n :=
  (redClassEquivCanonical n valid_hasRootedNumbering).trans (canonicalEquivDiagram n)




end OMA.S_oeis_a006415.ChordProof

-- ExpandedContour.lean
namespace OMA.S_oeis_a006415.SixSlots

def readType (p : Event × Event) : Nat × Nat := (p.1.1/6,p.2.1/6)

theorem type_read {n : Nat} (w : WeightedSupport n) (p : CopyOf w) :
    readType (expandedPair w p) = (p.1.val.1.val,p.1.val.2.val) := by
  obtain ⟨e,i⟩ := p
  simp [readType, expandedPair, expand, block_source]

/-- Count copies after projecting actual pairs of endpoints back to their gaps. -/
theorem projected_multiplicity {n : Nat} (w : WeightedSupport n) (e : occupied w.2.1) :
    Nat.card {p : CopyOf w // readType (expandedPair w p) = (e.val.1.val,e.val.2.val)}
      = edgeMultiplicity w e := by
  have h (p : CopyOf w) :
      readType (expandedPair w p) = (e.val.1.val,e.val.2.val) ↔ p.1 = e := by
    rw [type_read]
    constructor
    · intro he
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))
    · intro he
      rw [he]
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans (Equiv.sigmaSubtype e))]
  simp

abbrev ContourDart {n : Nat} (w : WeightedSupport n) := Slot ⊕ (CopyOf w × Bool)

def position {n : Nat} (w : WeightedSupport n) : ContourDart w → Event
  | .inl r => (block r r, 0)
  | .inr (p, false) => (expandedPair w p).1
  | .inr (p, true) => (expandedPair w p).2

private theorem block_inj :
    ∀ a b c d : Slot, block a b = block c d → a = c ∧ b = d := by decide

theorem position_injective {n : Nat} (w : WeightedSupport n) : Function.Injective (position w) := by
  rintro (r|⟨⟨e,i⟩,t⟩) (s|⟨⟨f,j⟩,u⟩) h
  · exact congrArg Sum.inl (block_inj _ _ _ _ (congrArg Prod.fst h)).1
  · have hf := (occupied_rules _).1 _ f.prop
    have hfn := ne_of_lt hf
    cases u <;> dsimp [position, expandedPair, expand] at h <;>
      obtain ⟨h₁,h₂⟩ := block_inj _ _ _ _ (congrArg Prod.fst h) <;> grind
  · have he := (occupied_rules _).1 _ e.prop
    have hen := ne_of_lt he
    cases t <;> dsimp [position, expandedPair, expand] at h <;>
      obtain ⟨h₁,h₂⟩ := block_inj _ _ _ _ (congrArg Prod.fst h) <;> grind
  · have he := (occupied_rules _).1 _ e.prop
    have hen := ne_of_lt he
    have hf := (occupied_rules _).1 _ f.prop
    have hfn := ne_of_lt hf
    cases t <;> cases u <;> dsimp [position, expandedPair, expand] at h <;>
      obtain ⟨h₁,h₂⟩ := block_inj _ _ _ _ (congrArg Prod.fst h)
    · have hef : e = f := Subtype.ext (Prod.ext h₁ h₂)
      subst f
      have hij : i = j := Fin.ext (congrArg Prod.snd h)
      subst j
      rfl
    · rw [h₁,h₂] at he
      exact False.elim (lt_asymm hf he)
    · rw [h₁,h₂] at he
      exact False.elim (lt_asymm hf he)
    · have hef : e = f := Subtype.ext (Prod.ext h₂ h₁)
      subst f
      have heq := congrArg Prod.snd h
      dsimp at heq
      have hi := i.isLt
      have hj := j.isLt
      have hij : i = j := by apply Fin.ext; omega
      subst j
      rfl

theorem contour_card {n : Nat} (w : WeightedSupport n) :
    Fintype.card (ContourDart w) = 2*(n+3) := by
  rw [Fintype.card_sum, Fintype.card_prod, copy_count]
  simp [Slot]
  omega

abbrev contourOrder {n : Nat} (w : WeightedSupport n) : LinearOrder (ContourDart w) :=
  LinearOrder.lift' (fun d => toLex (position w d)) ((toLex.injective).comp (position_injective w))

/-- The canonical positions used by MapData, obtained by sorting all events. -/
def contourNumbering {n : Nat} (w : WeightedSupport n) : ContourDart w ≃ Dart n := by
  letI := contourOrder w
  exact (monoEquivOfFin _ (contour_card w)).symm.toEquiv

end OMA.S_oeis_a006415.SixSlots

-- ProofBridge.lean
namespace OMA.S_oeis_a006415

/-- This is the remaining cardinality identification for the original dart definition.
The two data types count actual objects: rooted map orbits and weighted hexagon supports. -/
theorem irvine_iff_red_models :
    IrvineConjecture ↔ ∀ n, Nat.card (ChordProof.RedRootedClasses n) =
      Nat.card (SixSlots.WeightedSupport n) := by
  constructor
  · intro h n
    have left := ChordProof.red_root_ratio n
    rw [h n] at left
    have right := SixSlots.weightedSupport_irvine n
    have size : 2 * (n + 3) = 2*n + 6 := by omega
    rw [size] at left
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*n + 6) (left.symm.trans right.symm)
  · intro h n
    have left := ChordProof.red_root_ratio n
    have size : 2 * (n + 3) = 2*n + 6 := by omega
    rw [size, h n] at left
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (left.trans (SixSlots.weightedSupport_irvine n))

/-- The contour is now normalized at the actual red root. No choice of
a numbering remains among the hypotheses of this criterion. -/
theorem irvine_iff_contour_support :
    IrvineConjecture ↔ ∀ n, Nat.card (ChordProof.RedDiagrams n) =
      Nat.card (SixSlots.WeightedSupport n) := by
  rw [irvine_iff_red_models]
  apply forall_congr'
  intro n
  rw [Nat.card_congr (ChordProof.redClassEquivDiagram n)]

/-- Two injections between the concrete models suffice; their implementations
need not make definitionally identical choices of proofs or finite orders. -/
theorem irvine_of_diagram_embeddings
    (read : ∀ n, ChordProof.RedDiagrams n ↪ SixSlots.WeightedSupport n)
    (expand : ∀ n, SixSlots.WeightedSupport n ↪ ChordProof.RedDiagrams n) :
    IrvineConjecture := by
  apply irvine_iff_contour_support.mpr
  intro n
  let : Finite (ChordProof.RedDiagrams n) := Finite.of_injective
    (ChordProof.redClassEquivDiagram n).symm (ChordProof.redClassEquivDiagram n).symm.injective
  exact le_antisymm (Nat.card_le_card_of_injective (read n) (read n).injective)
    (Nat.card_le_card_of_injective (expand n) (expand n).injective)

end OMA.S_oeis_a006415

-- RedProjection.lean
namespace OMA.S_oeis_a006415.ChordProof
open Equiv Equiv.Perm

variable {n : ℕ}

/-- A numbered colored pairing with the numerical boundary data. Neither face
number, nonseparability, nor the tree condition is required. -/
structure PositionedPairing (n : ℕ) where
  val : ColoredPairing n
  free : ∀ x, val.partner x ≠ x
  blueCard : val.blue.card = 2*n
  rootRed : (0 : Dart n) ∉ val.blue

def RedDiagrams.positioned (d : RedDiagrams n) : PositionedPairing n :=
  ⟨d.val, d.property.1.2.1, d.property.1.2.2.2.2.2.2.2.1, d.property.2⟩

instance : Coe (RedDiagrams n) (PositionedPairing n) := ⟨RedDiagrams.positioned⟩

def redPositions (d : PositionedPairing n) : Finset (Dart n) := d.val.blueᶜ

theorem redPositions_card (d : PositionedPairing n) : (redPositions d).card = 6 := by
  have h : d.val.blue.card = 2*n := d.blueCard
  simp [redPositions, Finset.card_compl, Fintype.card_fin, h, Dart]
  omega

def redOrder (d : PositionedPairing n) : Fin 6 ≃o (redPositions d) :=
  (redPositions d).orderIsoOfFin (redPositions_card d)

def redPos (d : PositionedPairing n) (i : Fin 6) : Dart n := (redOrder d i).val

theorem redPos_red (d : PositionedPairing n) (i : Fin 6) : redPos d i ∉ d.val.blue :=
  Finset.mem_compl.mp (redOrder d i).property

theorem redPos_strict (d : PositionedPairing n) : StrictMono (redPos d) :=
  (redOrder d).strictMono

theorem redPos_zero (d : PositionedPairing n) : redPos d 0 = 0 := by
  let z : redPositions d := ⟨0,Finset.mem_compl.mpr d.rootRed⟩
  obtain ⟨j,hj⟩ := (redOrder d).surjective z
  have hz : redPos d j = 0 := congrArg Subtype.val hj
  have h := (redPos_strict d).monotone (Fin.zero_le j)
  exact le_antisymm (hz ▸ h) (Fin.zero_le _)

theorem redPos_range (d : PositionedPairing n) (x : Dart n) :
    (∃ i, redPos d i = x) ↔ x ∉ d.val.blue := by
  constructor
  · rintro ⟨i,rfl⟩; exact redPos_red _ _
  · intro h
    obtain ⟨i,hi⟩ := (redOrder d).surjective ⟨x,Finset.mem_compl.mpr h⟩
    exact ⟨i,congrArg Subtype.val hi⟩

/-- Red endpoint i precedes gap i. The definition also assigns that red
endpoint itself to its own gap, making inequalities uniform. -/
def gap (d : PositionedPairing n) (x : Dart n) : Fin 6 :=
  (Finset.univ.filter fun i => redPos d i ≤ x).max' ⟨0, by simp [redPos_zero]⟩

theorem redPos_gap_le (d : PositionedPairing n) (x : Dart n) : redPos d (gap d x) ≤ x := by
  unfold gap
  exact (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter fun i => redPos d i ≤ x) _)).2

theorem redPos_le_iff (d : PositionedPairing n) (i : Fin 6) (x : Dart n) :
    redPos d i ≤ x ↔ i ≤ gap d x := by
  constructor
  · intro h
    exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · exact fun h => ((redPos_strict d).monotone h).trans (redPos_gap_le d x)

theorem gap_redPos (d : PositionedPairing n) (i : Fin 6) : gap d (redPos d i) = i :=
  le_antisymm ((redPos_strict d).le_iff_le.mp (redPos_gap_le d _))
    ((redPos_le_iff d _ _).mp le_rfl)

theorem gap_monotone (d : PositionedPairing n) : Monotone (gap d) :=
  fun _ _ h => (redPos_le_iff d _ _).mp ((redPos_gap_le d _).trans h)

private theorem red_stable (d : PositionedPairing n) {x : Dart n} (hx : x ∉ d.val.blue) :
    d.val.partner x ∈ redPositions d := Finset.mem_compl.mpr (fun h => hx ((d.val.stable x).2 h))

def redMate (d : PositionedPairing n) (i : Fin 6) : Fin 6 :=
  (redOrder d).symm ⟨d.val.partner (redPos d i),red_stable d (redPos_red d i)⟩

theorem redPos_mate (d : PositionedPairing n) (i : Fin 6) :
    redPos d (redMate d i) = d.val.partner (redPos d i) :=
  congrArg Subtype.val ((redOrder d).apply_symm_apply _)

theorem redMate_involutive (d : PositionedPairing n) : Function.Involutive (redMate d) := by
  intro i
  apply (redPos_strict d).injective
  rw [redPos_mate, redPos_mate]
  exact congrArg (fun (p : Perm (Dart n)) => p (redPos d i)) d.val.invol

theorem redMate_ne (d : PositionedPairing n) (i : Fin 6) : redMate d i ≠ i := by
  intro h
  have hm := redPos_mate d i
  rw [h] at hm
  exact d.free _ hm.symm

def redPerm (d : PositionedPairing n) : Perm (Fin 6) := (redMate_involutive d).toPerm _

def reducedFace (d : PositionedPairing n) : Perm (Fin 6) := finRotate 6 * redPerm d

def face (d : PositionedPairing n) : Perm (Dart n) := d.val.decode.rotation * d.val.partner

theorem face_blue (d : PositionedPairing n) {x : Dart n} (hx : x ∈ d.val.blue) :
    face d x = clockwise n x := by
  have hh : d.val.partner (d.val.partner x) = x :=
    congrArg (fun (p : Perm (Dart n)) => p x) d.val.invol
  change clockwise n (if d.val.partner x ∈ d.val.blue then d.val.partner (d.val.partner x) else d.val.partner x) = _
  simp [(d.val.stable x).1 hx,hh]

theorem face_at_red (d : PositionedPairing n) (i : Fin 6) :
    face d (redPos d i) = clockwise n (redPos d (redMate d i)) := by
  rw [redPos_mate]
  change clockwise n (if d.val.partner (redPos d i) ∈ d.val.blue then _ else _) = _
  rw [if_neg (Finset.mem_compl.mp (red_stable d (redPos_red d i)))]

/-- First red slot reached from x by going clockwise, counting x itself. -/
def nextRed (d : PositionedPairing n) (x : Dart n) : Fin 6 :=
  if x ∈ d.val.blue then finRotate 6 (gap d x) else gap d x

theorem nextRed_redPos (d : PositionedPairing n) (i : Fin 6) : nextRed d (redPos d i) = i := by
  simp [nextRed, redPos_red, gap_redPos]

private theorem clockwise_val (x : Dart n) :
    (clockwise n x).val = (x.val+1) % (2*(n+3)) := by
  rw [finRotate_apply, Fin.val_add]
  have h : (1 : Dart n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2*(n+3))
  rw [h]

theorem nextRed_clockwise (d : PositionedPairing n) (x : Dart n) :
    nextRed d (clockwise n x) = finRotate 6 (gap d x) := by
  generalize hy : clockwise n x = y
  have hv := clockwise_val x
  rw [hy] at hv
  by_cases hsmall : x.val+1 < 2*(n+3)
  · rw [Nat.mod_eq_of_lt hsmall] at hv
    have hxy : x < y := (show x.val < y.val by omega)
    by_cases blue : y ∈ d.val.blue
    · have hlt : redPos d (gap d y) < y := lt_of_le_of_ne (redPos_gap_le _ _) (by
        intro he; exact redPos_red d _ (he ▸ blue))
      have hle : redPos d (gap d y) ≤ x := (show (redPos d (gap d y)).val ≤ x.val by
        change (redPos d (gap d y)).val < y.val at hlt; omega)
      have eq := le_antisymm ((redPos_le_iff _ _ _).mp hle) (gap_monotone d hxy.le)
      simp [nextRed,blue,eq]
    · obtain ⟨j,hj⟩ := (redPos_range _ _).2 blue
      have hgj : gap d x < j := lt_of_not_ge (fun h =>
        (not_le_of_gt hxy) (hj ▸ (redPos_le_iff d j x).2 h))
      have hjv : j.val = (gap d x).val+1 := by
        change (gap d x).val < j.val at hgj
        by_contra hn
        let k : Fin 6 := ⟨(gap d x).val+1,by omega⟩
        have hkj : k < j := (show (gap d x).val+1 < j.val by omega)
        have hk := (redPos_strict d) hkj
        rw [hj] at hk
        change (redPos d k).val < y.val at hk
        have hle : redPos d k ≤ x := (show (redPos d k).val ≤ x.val by omega)
        have hkg := (redPos_le_iff d k x).mp hle
        change (gap d x).val+1 ≤ (gap d x).val at hkg
        omega
      rw [nextRed, if_neg blue, ← hj, gap_redPos]
      apply Fin.ext
      rw [finRotate_apply,Fin.val_add_one_of_lt' (by omega : (gap d x).val+1 < 6)]
      exact hjv
  · have heq : x.val+1 = 2*(n+3) := by have := x.isLt; omega
    rw [heq,Nat.mod_self] at hv
    have hy0 : y = 0 := Fin.ext hv
    have hlast : gap d x = (5 : Fin 6) := by
      have hx : redPos d 5 ≤ x := (show (redPos d 5).val ≤ x.val by have := (redPos d 5).isLt; omega)
      have hh := (redPos_le_iff d 5 x).mp hx
      apply Fin.ext
      change 5 ≤ (gap d x).val at hh
      change (gap d x).val = 5
      omega
    rw [hy0,hlast,← redPos_zero d,nextRed_redPos]
    decide

theorem nextRed_face_step (d : PositionedPairing n) (x : Dart n) :
    nextRed d (face d x) = nextRed d x ∨ nextRed d (face d x) = reducedFace d (nextRed d x) := by
  by_cases hx : x ∈ d.val.blue
  · left
    rw [face_blue _ hx,nextRed_clockwise,nextRed,if_pos hx]
  · obtain ⟨i,rfl⟩ := (redPos_range d x).2 hx
    right
    rw [face_at_red,nextRed_clockwise,gap_redPos,nextRed_redPos]
    rfl

private theorem red_target_self (d : PositionedPairing n) {x : Dart n} (hx : x ∉ d.val.blue) :
    redPos d (nextRed d x) = x := by
  obtain ⟨i,rfl⟩ := (redPos_range d x).2 hx
  rw [nextRed_redPos]

/-- The erased blue run connects each dart to the red dart representing it. -/
theorem face_to_red (d : PositionedPairing n) (x : Dart n) :
    (face d).SameCycle x (redPos d (nextRed d x)) := by
  by_cases hx : x ∈ d.val.blue
  · let y := clockwise n x
    have hs : (face d).SameCycle x y := by
      rw [show y = face d x from (face_blue d hx).symm]
      exact SameCycle.rfl.apply_right
    have he : nextRed d y = nextRed d x := by
      rw [show nextRed d y = _ from nextRed_clockwise d x]
      simp [nextRed,hx]
    rw [← he]
    by_cases hy : y ∈ d.val.blue
    · have hv : x.val < y.val := by
        have h := clockwise_val x
        change y.val = _ at h
        by_cases hlt : x.val+1 < 2*(n+3)
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · have heq : x.val+1 = 2*(n+3) := by have := x.isLt; omega
          rw [heq,Nat.mod_self] at h
          have e : y = 0 := Fin.ext h
          exact False.elim (d.rootRed ((congrArg (fun z => z ∈ d.val.blue) e).mp hy))
      exact hs.trans (face_to_red d y)
    · rw [red_target_self d hy]; exact hs
  · rw [red_target_self d hx]
termination_by 2*(n+3) - x.val
decreasing_by have := y.isLt; omega

theorem expand_red_cycle (d : PositionedPairing n) (i j : Fin 6)
    (h : (reducedFace d).SameCycle i j) : (face d).SameCycle (redPos d i) (redPos d j) := by
  have hs (k : Fin 6) : (face d).SameCycle (redPos d k) (redPos d (reducedFace d k)) := by
    have hp := face_to_red d (face d (redPos d k))
    rw [face_at_red,nextRed_clockwise,gap_redPos] at hp
    have h1 : (face d).SameCycle (redPos d k) (face d (redPos d k)) := SameCycle.rfl.apply_right
    rw [face_at_red] at h1
    exact h1.trans hp
  obtain ⟨t,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction t with
  | zero => simpa using (SameCycle.refl (face d) (redPos d i))
  | succ t ih => rw [pow_succ',mul_apply]; exact ih.trans (hs _)

theorem project_face_cycle (d : PositionedPairing n) (x y : Dart n) :
    (face d).SameCycle x y ↔ (reducedFace d).SameCycle (nextRed d x) (nextRed d y) := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction t with
    | zero => simpa using (SameCycle.refl (reducedFace d) (nextRed d x))
    | succ t ih =>
      rw [pow_succ',mul_apply]
      rcases nextRed_face_step d ((face d^t) x) with h | h
      · rw [h]; exact ih
      · rw [h]; exact ih.apply_right
  · intro h
    exact (face_to_red d x).trans ((expand_red_cycle d _ _ h).trans (face_to_red d y).symm)

section OrbitMinima
variable {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]

noncomputable def minima (a : Perm X) : Finset X := by
  classical
  exact Finset.univ.filter fun x => ∀ k : ℕ, x ≤ (a^k) x

private noncomputable def least (a : Perm X) (x : X) : X := by
  classical
  exact (Finset.univ.filter (a.SameCycle x)).min' ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.rfl⟩⟩

private theorem belongs (a : Perm X) (x : X) : a.SameCycle x (least a x) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

private theorem lower (a : Perm X) {x y : X} (h : a.SameCycle x y) : least a x ≤ y := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

private theorem same_least {a : Perm X} {x y : X} (h : a.SameCycle x y) :
    least a x = least a y := le_antisymm
  (lower a (h.trans (belongs a _))) (lower a (h.symm.trans (belongs a _)))

private theorem mem_minima (a : Perm X) (x : X) : x ∈ minima a ↔ least a x = x := by
  classical
  simp only [minima,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (belongs a x).exists_nat_pow_eq
    exact le_antisymm (lower a SameCycle.rfl) (hk ▸ h k)
  · intro h k
    calc
      x = least a x := h.symm
      _ ≤ (a^k) x := lower a (show a.SameCycle x ((a^k) x) from ⟨(k:ℤ),by simp⟩)

/-- A surjective map of finite dart sets which reflects and preserves orbit
equivalence induces a bijection of their cycle minima. -/
theorem cycle_count_projection (a : Perm X) (b : Perm Y) (π : X → Y) (s : Y → X)
    (section_eq : ∀ i, π (s i) = i)
    (orbits : ∀ x y, a.SameCycle x y ↔ b.SameCycle (π x) (π y)) :
    (minima a).card = (minima b).card := by
  classical
  apply Finset.card_bij' (fun x _ => least b (π x)) (fun y _ => least a (s y))
  · intro x _; exact (mem_minima _ _).2 (same_least (belongs b _).symm)
  · intro y _; exact (mem_minima _ _).2 (same_least (belongs a _).symm)
  · intro x hx
    apply (same_least (y := x) ?_).trans ((mem_minima _ _).1 hx)
    apply (orbits _ _).2
    rw [section_eq]
    exact (belongs b _).symm
  · intro y hy
    apply (same_least (y := y) ?_).trans ((mem_minima _ _).1 hy)
    have h := (orbits _ _).1 (belongs a (s y)).symm
    rwa [section_eq] at h

end OrbitMinima

/-- Deleting all blue positions preserves the face count for every positioned
pairing, before any genus, tree, or nonseparability constraint is imposed. -/
theorem face_card_project (d : PositionedPairing n) :
    cycles (d.val.decode.rotation * d.val.partner) = (minima (reducedFace d)).card :=
  cycle_count_projection (face d) (reducedFace d) (nextRed d) (redPos d)
    (nextRed_redPos d) (project_face_cycle d)

/-- The projected red pairing of an original valid diagram has two faces. -/
theorem red_face_count (d : RedDiagrams n) : (minima (reducedFace d.positioned)).card = 2 :=
  (face_card_project d.positioned).symm.trans d.property.1.2.2.2.1



end OMA.S_oeis_a006415.ChordProof

-- BuildPairing.lean
namespace OMA.S_oeis_a006415.SixSlots

def redPattern {n : Nat} (w : WeightedSupport n) : List Edge := w.2.1.2.1.val.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem red_rules : ∀ j : Fin 10, ∀ d : diagonalEntries j,
    ∀ i : Slot, pairMate d.val.1 (pairMate d.val.1 i) = i ∧ pairMate d.val.1 i ≠ i := by decide

private theorem red_rule {n : Nat} (w : WeightedSupport n) (i : Slot) :
    pairMate (redPattern w) (pairMate (redPattern w) i) = i ∧ pairMate (redPattern w) i ≠ i := by
  have hj : w.2.1.1.val < 10 := by
    have := w.2.1.1.isLt
    have := w.1.isLt
    omega
  exact red_rules ⟨w.2.1.1.val,hj⟩ w.2.1.2.1 i

def flipDart {n : Nat} (w : WeightedSupport n) : ContourDart w → ContourDart w
  | .inl r => .inl (pairMate (redPattern w) r)
  | .inr (p,t) => .inr (p,!t)

theorem flip_twice {n : Nat} (w : WeightedSupport n) : Function.Involutive (flipDart w) := by
  rintro (r|⟨p,t⟩)
  · exact congrArg Sum.inl (red_rule w r).1
  · cases t <;> rfl

theorem flip_ne {n : Nat} (w : WeightedSupport n) (x : ContourDart w) : flipDart w x ≠ x := by
  rcases x with r|⟨p,t⟩
  · intro h
    exact (red_rule w r).2 (Sum.inl.inj h)
  · cases t <;> simp [flipDart]

def geometricPartner {n : Nat} (w : WeightedSupport n) : Equiv.Perm (Dart n) :=
  let e := contourNumbering w
  let f : Equiv.Perm (ContourDart w) := ⟨_,_,flip_twice w,flip_twice w⟩
  e.symm.trans (f.trans e)

@[simp] theorem partner_index {n : Nat} (w : WeightedSupport n) (p : ContourDart w) :
    geometricPartner w (contourNumbering w p) = contourNumbering w (flipDart w p) := by
  simp [geometricPartner]
  rfl

def geometricBlue {n : Nat} (w : WeightedSupport n) : Finset (Dart n) :=
  Finset.univ.filter fun z => ((contourNumbering w).symm z).isRight

@[simp] theorem blue_index {n : Nat} (w : WeightedSupport n) (p : ContourDart w) :
    contourNumbering w p ∈ geometricBlue w ↔ p.isRight := by simp [geometricBlue]

def toColoredPairing {n : Nat} (w : WeightedSupport n) : ChordProof.ColoredPairing n where
  partner := geometricPartner w
  blue := geometricBlue w
  invol := by
    apply Equiv.ext
    intro z
    obtain ⟨p,rfl⟩ := (contourNumbering w).surjective z
    simp [Equiv.Perm.mul_apply, flip_twice w p]
  stable := by
    intro z
    obtain ⟨p,rfl⟩ := (contourNumbering w).surjective z
    rw [partner_index, blue_index, blue_index]
    rcases p with r|⟨p,t⟩ <;> rfl

theorem contour_zero {n : Nat} (w : WeightedSupport n) :
    contourNumbering w (.inl 0) = 0 := by
  let _ := contourOrder w
  let e := (monoEquivOfFin _ (contour_card w)).symm
  change e (Sum.inl 0) = 0
  apply le_antisymm _ (Fin.zero_le _)
  have hmin (d : ContourDart w) : Sum.inl 0 ≤ d := by
    change toLex (position w (.inl 0)) ≤ toLex (position w d)
    rw [Prod.Lex.toLex_le_toLex]
    change (0 < (position w d).1 ∨ 0 = (position w d).1 ∧ 0 ≤ (position w d).2)
    omega
  simpa using e.monotone (hmin (e.symm 0))

theorem root_red {n : Nat} (w : WeightedSupport n) : 0 ∉ (toColoredPairing w).blue := by
  change 0 ∉ geometricBlue w
  rw [← contour_zero w, blue_index]
  exact Bool.noConfusion

theorem expanded_partner_fixedpoint_free {n : Nat} (w : WeightedSupport n) (x : Dart n) :
    (toColoredPairing w).partner x ≠ x := by
  obtain ⟨p,rfl⟩ := (contourNumbering w).surjective x
  simpa [toColoredPairing] using flip_ne w p

theorem numbering_lt {n : Nat} (w : WeightedSupport n) (p q : ContourDart w) :
    contourNumbering w p < contourNumbering w q ↔ before (position w p) (position w q) := by
  let _ := contourOrder w
  change (monoEquivOfFin _ (contour_card w)).symm p < (monoEquivOfFin _ (contour_card w)).symm q ↔ _
  rw [OrderIso.lt_iff_lt]
  exact Prod.Lex.toLex_lt_toLex

def indexedEnds {n : Nat} (w : WeightedSupport n) (p : CopyOf w) : Dart n × Dart n :=
  (contourNumbering w (.inr (p,false)), contourNumbering w (.inr (p,true)))

theorem numbered_blue_noncrossing {n : Nat} (w : WeightedSupport n) (p q : CopyOf w) :
    ¬alternates (· < ·) (indexedEnds w p) (indexedEnds w q) := by
  simpa only [alternates, indexedEnds, numbering_lt, position] using all_expanded_noncrossing w p q

noncomputable def blueCopyEquiv {n : Nat} (w : WeightedSupport n) : (CopyOf w × Bool) ≃ geometricBlue w :=
  Equiv.ofBijective (fun p => ⟨contourNumbering w (.inr p), (blue_index w _).2 rfl⟩) (by
    constructor
    · intro p q h
      exact Sum.inr.inj ((contourNumbering w).injective (congrArg Subtype.val h))
    · rintro ⟨z,hz⟩
      obtain ⟨q,rfl⟩ := (contourNumbering w).surjective z
      rcases q with r|p
      · have h := (blue_index w _).1 hz
        simp at h
      · exact ⟨p,rfl⟩)

theorem blue_card {n : Nat} (w : WeightedSupport n) : (toColoredPairing w).blue.card = 2*n := by
  have h := Fintype.card_congr (blueCopyEquiv w)
  simp only [Fintype.card_prod, Fintype.card_bool, copy_count, Fintype.card_coe] at h
  change (geometricBlue w).card = 2*n
  rw [← h, Nat.mul_comm]

end OMA.S_oeis_a006415.SixSlots

-- BlueSupport.lean
namespace OMA.S_oeis_a006415.ChordProof
open Equiv SixSlots

variable {n : ℕ}

/-- One representative of every blue chord, chosen by its lesser dart. -/
def blueReps (p : PositionedPairing n) : Finset (Dart n) := Audit.smallEnds p.val.partner p.val.blue

/-- This is an ordered pair on representatives since gap is monotone. -/
def blueType (p : PositionedPairing n) (x : Dart n) : Edge :=
  (gap p x,gap p (p.val.partner x))

def blueSupport (p : PositionedPairing n) : Finset Edge := (blueReps p).image (blueType p)

def blueFiber (p : PositionedPairing n) (e : Edge) : Finset (Dart n) :=
  (blueReps p).filter fun x => blueType p x = e

def blueMultiplicity (p : PositionedPairing n) (e : Edge) : ℕ := (blueFiber p e).card

theorem blueReps_card (p : PositionedPairing n) : (blueReps p).card = n := by
  have hi (z : Dart n) : p.val.partner (p.val.partner z) = z :=
    congrArg (fun (a : Perm (Dart n)) => a z) p.val.invol
  have h := Audit.twice_smallEnds p.val.partner p.val.blue hi p.free p.val.stable
  rw [p.blueCard] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

theorem blueType_ordered (p : PositionedPairing n) {x : Dart n} (hx : x ∈ blueReps p) :
    (blueType p x).1 ≤ (blueType p x).2 :=
  gap_monotone p (Finset.mem_filter.mp hx).2.le

theorem mem_blueSupport (p : PositionedPairing n) (e : Edge) :
    e ∈ blueSupport p ↔ 0 < blueMultiplicity p e := by
  simp only [blueSupport,blueMultiplicity,blueFiber,Finset.card_pos,Finset.Nonempty,
    Finset.mem_image,Finset.mem_filter]

theorem blueMultiplicity_sum (p : PositionedPairing n) :
    ∑ e ∈ blueSupport p, blueMultiplicity p e = n := by
  change ∑ e ∈ (blueReps p).image (blueType p), ((blueReps p).filter fun x => blueType p x = e).card = n
  rw [← Finset.card_eq_sum_card_image, blueReps_card]

end OMA.S_oeis_a006415.ChordProof

-- GapGeometry.lean
namespace OMA.S_oeis_a006415.ChordProof
open Equiv OMA.S_oeis_a006415.Audit OMA.S_oeis_a006415.SixSlots
variable {n : ℕ}

/-- Endpoint order is strict on blue darts and weak at a red boundary. -/
theorem red_before_blue (d : PositionedPairing n) (i : Slot) {x : Dart n}
    (hx : x ∈ d.val.blue) : redPos d i < x ↔ i ≤ gap d x := by
  rw [← redPos_le_iff]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (fun e => redPos_red d i (e ▸ hx))⟩

theorem blue_before_red (d : PositionedPairing n) (i : Slot) (x : Dart n) :
    x < redPos d i ↔ gap d x < i := by
  simpa [not_le] using not_congr (redPos_le_iff d i x)

theorem alternate_one_side {p q u v : ℕ} (hu : u≠p) (hu' : u≠q)
    (hv : v≠p) (hv' : v≠q) :
    Alternates p q u v ↔ (Between p q u ↔ ¬Between p q v) := by
  unfold Alternates Between; omega

theorem sorted_cross_iff {p q u v : Slot} (hp : p<q) (hu : u<v) :
    cross (p,q) (u,v) = true ↔ Alternates p.val q.val u.val v.val := by
  change (decide (p<u) && decide (u<q) && decide (q<v) ||
    decide (u<p) && decide (p<v) && decide (v<q)) = true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold Alternates Between
  simp only [Fin.lt_def] at *
  omega

theorem blue_red_iff_meets (d : PositionedPairing n) {x y : Dart n}
    (hx : x∈d.val.blue) (hy : y∈d.val.blue) (xy : x≤y) (i j : Slot) :
    Alternates x.val y.val (redPos d i).val (redPos d j).val ↔
      meets (i,j) (gap d x,gap d y) = true := by
  have distinct (z : Dart n) (hz : z∈d.val.blue) (t : Slot) :
      (redPos d t).val ≠ z.val := fun e => redPos_red d t (Fin.ext e ▸ hz)
  rw [alternate_one_side (distinct x hx i) (distinct y hy i) (distinct x hx j) (distinct y hy j)]
  have inside (t : Slot) : Between x.val y.val (redPos d t).val ↔
      gap d x < t ∧ t ≤ gap d y := by
    have a := blue_before_red d t x
    have b := red_before_blue d t hy
    change x.val < (redPos d t).val ↔ _ at a
    change (redPos d t).val < y.val ↔ _ at b
    change x.val ≤ y.val at xy
    unfold Between
    constructor
    · rintro (⟨p,q⟩|⟨p,q⟩)
      · exact ⟨a.1 p,b.1 q⟩
      · omega
    · rintro ⟨p,q⟩; exact .inl ⟨a.2 p,b.2 q⟩
  rw [inside,inside]
  by_cases a : gap d x < i <;> by_cases b : i ≤ gap d y <;>
    by_cases c : gap d x < j <;> by_cases e : j ≤ gap d y <;> simp [meets,a,b,c,e]

theorem red_red_iff_cross (d : PositionedPairing n) {i j k l : Slot}
    (ij : i<j) (kl : k<l) :
    Alternates (redPos d i).val (redPos d j).val (redPos d k).val (redPos d l).val ↔
      cross (i,j) (k,l) = true := by
  rw [sorted_cross_iff ij kl]
  unfold Alternates Between
  simp only [← Fin.lt_def,(redPos_strict d).lt_iff_lt]

theorem coarse_cross_forces_cross (d : PositionedPairing n)
    {x y p q : Dart n}
    (h : cross (gap d x,gap d y) (gap d p,gap d q)=true) :
    Alternates x.val y.val p.val q.val := by
  have strict (s t : Dart n) (h : gap d s < gap d t) : s<t :=
    lt_of_not_ge (fun H => (not_le_of_gt h) (gap_monotone d H))
  simp only [cross,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Alternates Between
  rcases h with ⟨⟨l,m⟩,h⟩|⟨⟨l,m⟩,h⟩
  · have l := strict _ _ l; have m := strict _ _ m; have h := strict _ _ h
    simp only [Fin.lt_def] at l m h; omega
  · have l := strict _ _ l; have m := strict _ _ m; have h := strict _ _ h
    simp only [Fin.lt_def] at l m h; omega

theorem equivGen_closed {α : Type*} {E : α → α → Prop} {P : α → Prop}
    (he : ∀ u v, E u v → (P u ↔ P v)) {x y : α}
    (h : Relation.EqvGen E x y) : P x ↔ P y := by
  induction h with
  | rel x y h => exact he x y h
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

private theorem meets_same_gap : ∀ i j k : Slot, meets (i,j) (k,k)=false := by decide

/-- An equal-gap blue chord would be an isolated vertex in the crossing
graph, since planar blue chords have no blue neighbors. -/
theorem distinct_blue_gaps (d : PositionedPairing n)
    (plan : BluePlanar d.val.partner d.val.blue)
    (conn : ChordConnected (N:=2*(n+2)+1) d.val.partner)
    {x : Dart n} (hx : x∈d.val.blue) : gap d x ≠ gap d (d.val.partner x) := by
  let a := d.val.partner
  have inv (z : Dart n) : a (a z)=z := congrArg (fun (p : Perm (Dart n)) => p z) d.val.invol
  have axb : a x∈d.val.blue := (d.val.stable x).1 hx
  intro equal
  have no_blue (z : Dart n) (zt : z∈d.val.blue) (gz : gap d z = gap d (a z)) :
      ∀ y, ¬ Cross (N:=2*(n+2)+1) a z y := by
    intro y
    by_cases yt : y∈d.val.blue
    · exact plan z zt y yt
    obtain ⟨i,rfl⟩ := (redPos_range d y).2 yt
    change ¬ Alternates z.val (a z).val (redPos d i).val (a (redPos d i)).val
    rw [show a (redPos d i)=redPos d (redMate d i) from (redPos_mate d i).symm]
    by_cases zlt : z ≤ a z
    · intro hc
      have m := (blue_red_iff_meets d zt ((d.val.stable z).1 zt) zlt i (redMate d i)).1 hc
      change meets (i,redMate d i) (gap d z,gap d (a z))=true at m
      rw [gz,meets_same_gap] at m
      contradiction
    · intro hc
      have alt := alternates_swap_left hc
      have m := (blue_red_iff_meets d ((d.val.stable z).1 zt) zt (le_of_not_ge zlt)
        i (redMate d i)).1 alt
      rw [← gz,meets_same_gap] at m
      contradiction
  let S := fun z => z=x ∨ z=a x
  have none (z : Dart n) (h : S z) : ∀ y, ¬ Cross (N:=2*(n+2)+1) a z y := by
    rcases h with eq|eq
    · subst z; exact no_blue x hx equal
    · subst z; exact no_blue (a x) axb (by rw [inv]; exact equal.symm)
  have he (u v : Dart n) (e : Bond (N:=2*(n+2)+1) a u v) : S u ↔ S v := by
    rcases e with eq|hc
    · subst v
      unfold S
      have ax : a u = x ↔ u = a x :=
        ⟨fun h => by simpa [inv] using congrArg a h, fun h => h ▸ inv x⟩
      rw [ax,a.injective.eq_iff]
      exact or_comm
    · exact ⟨fun hu => (none u hu v hc).elim,fun hv => (none v hv u ⟨hc.2,hc.1⟩).elim⟩
  have h0 := (equivGen_closed he (conn x 0)).1 (show S x from .inl rfl)
  rcases h0 with zz | zz
  · exact d.rootRed (zz ▸ hx)
  · exact d.rootRed (zz ▸ axb)


end OMA.S_oeis_a006415.ChordProof

-- ProjectedCensus.lean
namespace OMA.S_oeis_a006415.ChordProof
open Equiv Equiv.Perm SixSlots

variable {n : ℕ}

private theorem bounded_minimum (p : Perm Slot) (i : Slot) :
    (∀ j < 6, i ≤ (p^j) i) ↔ ∀ j : ℕ, i ≤ (p^j) i := by
  constructor
  · intro H j
    have hc : p.SameCycle i ((p^j) i) := ⟨(j : ℤ),by simp⟩
    by_cases fixed : p i = i
    · exact le_of_eq (hc.eq_of_left fixed)
    · obtain ⟨k,hk,he⟩ := hc.exists_pow_eq_of_mem_support (mem_support.mpr fixed)
      have hcard := (p.cycleOf i).support.card_le_univ
      change (p.cycleOf i).support.card ≤ 6 at hcard
      exact he ▸ H k (hk.trans_le hcard)
  · exact fun H j _ => H j

theorem six_faces_count (p : Perm Slot) (r : List Edge) (hm : ∀ i, faceNext r i = p i) :
    SixSlots.faces r = (minima p).card := by
  classical
  let good (i : Slot) := (List.range 6).all fun j => decide (i ≤ (faceNext r)^[j] i)
  have hitt (j : ℕ) (i : Slot) : (faceNext r)^[j] i = (p^j) i := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, ih, hm, pow_succ, mul_apply]
  have hli (i : Slot) : good i = true ↔ ∀ j : ℕ, i ≤ (p^j) i := by
    simpa [good, hitt] using bounded_minimum p i
  change (slots.filter good).length = _
  unfold slots
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter good)]
  congr 1
  ext i
  simp [minima, hli]

/-- Choose the unique matching of red slots in the census with the induced partners. -/
noncomputable def redList (p : PositionedPairing n) : reds.toFinset :=
  Classical.choose ((representative_of_mate (redMate p) (redMate_involutive p) (redMate_ne p)).exists)

theorem redList_mate (p : PositionedPairing n) (i : Slot) :
    pairMate (redList p).val i = redMate p i :=
  Classical.choose_spec ((representative_of_mate (redMate p) (redMate_involutive p) (redMate_ne p)).exists) i

theorem faces_of_mate (p : PositionedPairing n) (r : List Edge) (agree : ∀ i, redMate p i = pairMate r i) :
    cycles (p.val.decode.rotation * p.val.partner) = SixSlots.faces r := by
  rw [face_card_project]
  apply (six_faces_count (reducedFace p) r ?_).symm
  intro i
  change pairMate r i + 1 = finRotate 6 (redMate p i)
  rw [agree,finRotate_apply]

theorem original_faces_eq_census (p : PositionedPairing n) :
    cycles (p.val.decode.rotation * p.val.partner) = SixSlots.faces (redList p).val :=
  faces_of_mate p _ (fun i => (redList_mate p i).symm)

theorem redList_toroidal (d : RedDiagrams n) : (redList d.positioned).val ∈ torusReds := by
  have h : SixSlots.faces (redList d.positioned).val = 2 :=
    (original_faces_eq_census d.positioned).symm.trans d.property.1.2.2.2.1
  exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (redList d.positioned).property,by simp [h]⟩



end OMA.S_oeis_a006415.ChordProof

-- ReadGenerated.lean
namespace OMA.S_oeis_a006415.SixSlots
open ChordProof

def positioned {n : Nat} (w : WeightedSupport n) : PositionedPairing n :=
  ⟨toColoredPairing w, expanded_partner_fixedpoint_free w, blue_card w, root_red w⟩

private theorem red_index_strict {n : Nat} (w : WeightedSupport n) :
    StrictMono (fun i : Slot => contourNumbering w (.inl i)) := by
  intro a b h
  change a.val < b.val at h
  rw [numbering_lt]
  simp only [before, position, block]
  omega

private noncomputable def rawRedIso {n : Nat} (w : WeightedSupport n) :
    Slot ≃o redPositions (positioned w) := by
  let f (i : Slot) : redPositions (positioned w) :=
    ⟨contourNumbering w (.inl i), Finset.mem_compl.mpr (by
      change contourNumbering w (.inl i) ∉ geometricBlue w
      rw [blue_index]; exact Bool.noConfusion)⟩
  have hm : StrictMono f := red_index_strict w
  have onto : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨p,rfl⟩ := (contourNumbering w).surjective z
    rcases p with i|p
    · exact ⟨i,rfl⟩
    · have h := Finset.mem_compl.mp hz
      change contourNumbering w (.inr p) ∉ geometricBlue w at h
      exact (h ((blue_index _ _).2 rfl)).elim
  exact { Equiv.ofBijective f ⟨hm.injective,onto⟩ with map_rel_iff' := hm.le_iff_le }

theorem redPos_generated {n : Nat} (w : WeightedSupport n) (i : Slot) :
    redPos (positioned w) i = contourNumbering w (.inl i) := by
  have h := Subsingleton.elim (redOrder (positioned w)) (rawRedIso w)
  exact congrArg (fun e : Slot ≃o redPositions (positioned w) => (e i).val) h

theorem redMate_generated {n : Nat} (w : WeightedSupport n) (i : Slot) :
    redMate (positioned w) i = pairMate (redPattern w) i := by
  apply (redPos_strict (positioned w)).injective
  rw [redPos_mate,redPos_generated,redPos_generated]
  exact partner_index _ _

/-- Each red endpoint and its immediately following blue events are exactly
    the points with the given quotient on dividing the first coordinate by six. -/
def eventGap {n : Nat} (w : WeightedSupport n) : ContourDart w → Slot
  | .inl i => i
  | .inr (p,false) => p.1.val.1
  | .inr (p,true) => p.1.val.2

private theorem source_event {n : Nat} (w : WeightedSupport n) (p : ContourDart w) :
    (position w p).1 / 6 = (eventGap w p).val := by
  rcases p with i|⟨p,t⟩
  · exact block_source i i
  · cases t <;> apply block_source

theorem gap_generated {n : Nat} (w : WeightedSupport n) (p : ContourDart w) :
    gap (positioned w) (contourNumbering w p) = eventGap w p := by
  have iffFor (i : Slot) :
      i ≤ gap (positioned w) (contourNumbering w p) ↔ i ≤ eventGap w p := by
    rw [← redPos_le_iff, redPos_generated, ← not_lt, numbering_lt]
    have h := source_event w p
    change ¬((position w p).1 < block i i ∨ (position w p).1 = block i i ∧ (position w p).2 < 0) ↔ i.val ≤ (eventGap w p).val
    have hi : block i i = 6*i.val := by unfold block; omega
    rw [hi]
    omega
  exact le_antisymm ((iffFor _).mp le_rfl) ((iffFor _).mpr le_rfl)

end OMA.S_oeis_a006415.SixSlots

-- WeightedExt.lean
namespace OMA.S_oeis_a006415.SixSlots

def weightAt {n : Nat} (w : WeightedSupport n) (e : Edge) : Nat :=
  if h : e ∈ occupied w.2.1 then edgeMultiplicity w ⟨e,h⟩ else 0

theorem weightAt_pos {n : Nat} (w : WeightedSupport n) (e : Edge) :
    0 < weightAt w e ↔ e ∈ occupied w.2.1 := by
  by_cases h : e ∈ occupied w.2.1
  · simp [weightAt, h, edgeMultiplicity_pos]
  · simp [weightAt, h]

private theorem diag_mem {j : Nat} {d : List Edge × List Edge} (h : d ∈ diagonalEntries j) :
    d.1 ∈ reds ∧ d.2 ∈ supports diagonals ∧ d.2.length = j := by
  simp only [diagonalEntries, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r,hr,b,⟨hb,hl,_⟩,rfl⟩ := h
  exact ⟨(List.mem_filter.mp hr).1,hb,hl⟩

private theorem shape_decode {k : Fin 10} (s : Shape k) :
    (occupied s \ hexSides = s.2.1.val.2.toFinset) ∧
    (occupied s ∩ hexSides = s.2.2.val) := by
  obtain ⟨j,d,b⟩ := s
  have hb := (Finset.mem_powersetCard.mp b.prop).1
  have hdiag : ∀ e ∈ d.val.2.toFinset, e ∉ hexSides := by
    have h := (diag_mem d.prop).2.1
    have hs : ∀ b ∈ supports diagonals, ∀ e ∈ b, e ∉ hexSides := by decide
    simpa only [List.mem_toFinset] using hs _ h
  constructor <;> ext e <;> simp only [occupied, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] <;> grind

theorem shape_ext {k : Fin 10} (s t : Shape k)
    (hr : s.2.1.val.1 = t.2.1.val.1) (he : occupied s = occupied t) : s = t := by
  have hd : s.2.1.val.2.toFinset = t.2.1.val.2.toFinset := by rw [← (shape_decode s).1, he, (shape_decode t).1]
  have hb : s.2.2.val = t.2.2.val := by rw [← (shape_decode s).2, he, (shape_decode t).2]
  have hlist := List.inj_on_of_nodup_map duplicate_free.2 (diag_mem s.2.1.prop).2.1
    (diag_mem t.2.1.prop).2.1 hd
  obtain ⟨i,d,b⟩ := s
  obtain ⟨j,f,c⟩ := t
  have hij : i=j := Fin.ext ((diag_mem d.prop).2.2.symm.trans ((congrArg List.length hlist).trans (diag_mem f.prop).2.2))
  subst j
  have hdf : d = f := Subtype.ext (Prod.ext hr hlist)
  have hbc : b = c := Subtype.ext hb
  subst f; subst c; rfl

private theorem copies_ext {n k : Nat} (v w : Copies n k)
    (h : ∀ i, multiplicity v i = multiplicity w i) : v=w := by
  have hs : (extras v).toMultiset = (extras w).toMultiset := by
    apply Multiset.ext.mpr
    intro i
    exact Nat.add_left_cancel (h i)
  have he : extras v = extras w := Subtype.ext hs
  by_cases hk : k ≤ n
  · simpa [extras, Copies, hk] using he
  · have e : Empty := by simpa [Copies,hk] using v
    exact e.elim

/-- A weight is completely determined by its red pairing and the function
    recording the number of blue copies between each pair of labelled gaps. -/
theorem weighted_ext {n : Nat} (u v : WeightedSupport n)
    (hr : redPattern u = redPattern v) (hw : weightAt u = weightAt v) : u = v := by
  have ho : occupied u.2.1 = occupied v.2.1 := by
    ext e
    rw [← weightAt_pos, ← weightAt_pos, hw]
  have hk : u.1 = v.1 := Fin.ext ((occupied_card u.2.1).symm.trans
    ((congrArg Finset.card ho).trans (occupied_card v.2.1)))
  obtain ⟨k,s,w⟩ := u
  obtain ⟨l,t,z⟩ := v
  dsimp at hk
  subst l
  have hst : s=t := shape_ext s t hr ho
  subst t
  have h : w = z := by
    apply copies_ext
    intro i
    let e := indexOccupied s i
    have hz := congrFun hw e.val
    simpa [weightAt, e.prop, edgeMultiplicity, e] using hz
  subst z
  rfl

end OMA.S_oeis_a006415.SixSlots

-- DiagramRigidity.lean
namespace OMA.S_oeis_a006415.ChordProof
open SixSlots Equiv
variable {n : ℕ}

def Separate (p : PositionedPairing n) : Prop :=
  ∀ x ∈ p.val.blue, gap p x ≠ gap p (p.val.partner x)

def kind (p : PositionedPairing n) (x : Dart n) : Edge :=
  (gap p x, if x ∈ p.val.blue then gap p (p.val.partner x) else gap p x)

private theorem mate_twice (p : PositionedPairing n) (x : Dart n) : p.val.partner (p.val.partner x) = x :=
  congrArg (fun (a : Perm (Dart n)) => a x) p.val.invol

private theorem gap_reflect_lt (p : PositionedPairing n) {x y : Dart n} (h : gap p x < gap p y) :
    x < y := lt_of_not_ge (fun h' => (not_le_of_gt h) (gap_monotone p h'))

private theorem kind_red (p : PositionedPairing n) {x : Dart n} (hx : x ∉ p.val.blue) :
    kind p x = (gap p x,gap p x) := by simp [kind,hx]

private theorem kind_blue (p : PositionedPairing n) {x : Dart n} (hx : x ∈ p.val.blue) :
    kind p x = blueType p x := by simp [kind,hx,blueType]

private theorem kind_mate (p : PositionedPairing n) {x : Dart n} (hx : x ∈ p.val.blue) :
    kind p (p.val.partner x) = (kind p x).swap := by
  simp [kind,hx,(p.val.stable x).1 hx,mate_twice]

private theorem blue_of_nondiag (p : PositionedPairing n) {x : Dart n} {i j : Slot}
    (e : kind p x = (i,j)) (hij : i ≠ j) : x ∈ p.val.blue := by
  by_contra h
  rw [kind_red p h] at e
  exact hij ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))

private def kinds (p : PositionedPairing n) (i j : Slot) :=
  Finset.univ.filter fun x => kind p x = (i,j)

private theorem kindCount_diag (p : PositionedPairing n) (sep : Separate p) (i : Slot) :
    (kinds p i i).card = 1 := by
  have single : kinds p i i = {redPos p i} := by
    ext x
    simp only [kinds,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro e
      have hn : x ∉ p.val.blue := by
        intro hx
        rw [kind_blue p hx] at e
        exact sep x hx ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)
      obtain ⟨j,rfl⟩ := (redPos_range p x).2 hn
      have hj : j = i := by simpa [kind,gap_redPos] using congrArg Prod.fst e
      rw [hj]
    · rintro rfl; simp [kind,redPos_red,gap_redPos]
  rw [single,Finset.card_singleton]

private theorem kindCount_up (p : PositionedPairing n) {i j : Slot} (hij : i < j) :
    kinds p i j = blueFiber p (i,j) := by
  ext x
  simp only [kinds,Finset.mem_filter,Finset.mem_univ,true_and,blueFiber,blueReps,Audit.smallEnds]
  constructor
  · intro e
    have hx := blue_of_nondiag p e hij.ne
    rw [kind_blue p hx] at e
    have h1 : gap p x = i := congrArg Prod.fst e
    have h2 : gap p (p.val.partner x) = j := congrArg Prod.snd e
    exact ⟨⟨hx,gap_reflect_lt p (by simpa only [h1,h2] using hij)⟩,e⟩
  · rintro ⟨⟨hx,_⟩,e⟩
    exact (kind_blue p hx).trans e

private theorem kindCount_reverse (p : PositionedPairing n) {i j : Slot} (hij : i ≠ j) :
    (kinds p i j).card = (kinds p j i).card := by
  have flip (u v : Slot) (huv : u ≠ v) (x : Dart n) (hx : x ∈ kinds p u v) :
      p.val.partner x ∈ kinds p v u := by
    have he := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(kind_mate p (blue_of_nondiag p he huv)).trans (congrArg Prod.swap he)⟩
  exact Finset.card_bij' (fun x _ => p.val.partner x) (fun x _ => p.val.partner x)
    (flip i j hij) (flip j i hij.symm) (fun x _ => mate_twice _ _) (fun x _ => mate_twice _ _)

theorem kind_histogram (p q : PositionedPairing n) (sp : Separate p) (sq : Separate q)
    (hc : blueMultiplicity p = blueMultiplicity q) (i j : Slot) :
    (kinds p i j).card = (kinds q i j).card := by
  rcases lt_trichotomy i j with h|h|h
  · rw [kindCount_up _ h,kindCount_up _ h]
    exact congrFun hc (i,j)
  · subst j; rw [kindCount_diag p sp,kindCount_diag q sq]
  · rw [kindCount_reverse p h.ne.symm,kindCount_reverse q h.ne.symm,kindCount_up _ h,kindCount_up _ h]
    exact congrFun hc (j,i)

private theorem block_across :
    ∀ g h a b : Slot, g < h → block g a < block h b := by decide

private theorem block_bad :
    ∀ g a b : Slot, a ≠ g → b ≠ g → block g b < block g a →
      (g < a ∧ a < b) ∨ (a < b ∧ b < g) ∨ (b < g ∧ g < a) := by decide

private theorem self_block_min : ∀ g a : Slot, block g g ≤ block g a := by decide

def blockLabel (p : PositionedPairing n) (x : Dart n) := block (kind p x).1 (kind p x).2

theorem blockLabel_monotone (p : PositionedPairing n) (sep : Separate p)
    (plan : Audit.BluePlanar p.val.partner p.val.blue) : Monotone (blockLabel p) := by
  intro x y hxy
  obtain hxy | rfl := lt_or_eq_of_le hxy
  case inr => rfl
  have hgap := gap_monotone p hxy.le
  obtain hgap | hg := lt_or_eq_of_le hgap
  · exact (block_across _ _ _ _ hgap).le
  by_cases hx : x ∈ p.val.blue
  · by_cases hy : y ∈ p.val.blue
    · by_contra h
      have h' := lt_of_not_ge h
      simp only [blockLabel,kind,hx,hy,if_true,hg] at h'
      have ha := (sep x hx).symm
      rw [hg] at ha
      rcases block_bad _ _ _ ha (sep y hy).symm h' with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
      all_goals
        have A := gap_reflect_lt p h1
        have B := gap_reflect_lt p h2
        have nc := plan x hx y hy
        simp only [Audit.Alternates,Audit.Between] at nc
        change x.val < y.val at hxy
        change _ < _ at A B
      · exact (by change y.val < (p.val.partner x).val at A
                  change (p.val.partner x).val < (p.val.partner y).val at B
                  omega)
      · have T : p.val.partner y < x := gap_reflect_lt p (hg ▸ h2)
        change (p.val.partner x).val < (p.val.partner y).val at A
        change (p.val.partner y).val < x.val at T
        omega
      · have T : p.val.partner y < x := gap_reflect_lt p (hg ▸ h1)
        change (p.val.partner y).val < x.val at T
        change y.val < (p.val.partner x).val at B
        omega
    · obtain ⟨i,rfl⟩ := (redPos_range p y).2 hy
      rw [gap_redPos] at hg
      have impossible := redPos_gap_le p x
      rw [hg] at impossible
      exact False.elim (not_lt_of_ge impossible hxy)
  · change block _ _ ≤ block _ _
    simp only [kind,hx,if_false,hg]
    apply self_block_min

private theorem threshold_counts (p q : PositionedPairing n) (sp : Separate p) (sq : Separate q)
    (hc : blueMultiplicity p = blueMultiplicity q) (t : ℕ) :
    (Finset.univ.filter (fun x => blockLabel p x ≤ t)).card =
      (Finset.univ.filter (fun x => blockLabel q x ≤ t)).card := by
  let T := Finset.univ.filter (fun e : Edge => block e.1 e.2 ≤ t)
  have H (d : PositionedPairing n) : (Finset.univ.filter (fun x => blockLabel d x ≤ t)).card =
      ∑ e ∈ T, (kinds d e.1 e.2).card := by
    calc
      _ = (Finset.univ.filter (fun x => kind d x ∈ T)).card := by
        congr 1
        ext x
        constructor
        · intro hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩⟩
        · intro hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2⟩
      _ = _ := by
        rw [← Finset.sum_card_fiberwise_eq_card_filter]
        apply Finset.sum_congr rfl
        rintro ⟨i,j⟩ _
        congr 1
  rw [H p,H q]
  exact Finset.sum_congr rfl (fun e _ => kind_histogram _ _ sp sq hc _ _)

private theorem monotone_counts_unique {X : Type} [Fintype X] [LinearOrder X] (f g : X → ℕ)
    (hf : Monotone f) (hg : Monotone g)
    (hc : ∀ t, (Finset.univ.filter (f · ≤ t)).card = (Finset.univ.filter (g · ≤ t)).card) :
    f = g := by
  classical
  have never (u v : X → ℕ) (hu : Monotone u) (hv : Monotone v)
      (h : ∀ t, (Finset.univ.filter (u · ≤ t)).card = (Finset.univ.filter (v · ≤ t)).card)
      (x : X) : ¬ u x < v x := by
    intro hlt
    let U := Finset.univ.filter (u · ≤ u x)
    let V := Finset.univ.filter (v · ≤ u x)
    have sub : V ⊆ U := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      have hyx : y < x := lt_of_not_ge (fun hxy => (not_le_of_gt hlt) ((hv hxy).trans hy'))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu hyx.le⟩
    have ne : V ≠ U := by
      intro eq
      have hx : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
      rw [← eq] at hx
      exact (not_le_of_gt hlt) (Finset.mem_filter.mp hx).2
    have short := Finset.card_lt_card (lt_of_le_of_ne sub ne)
    exact (ne_of_lt short) (h (u x)).symm
  funext x
  exact le_antisymm (le_of_not_gt (never g f hg hf (fun t => (hc t).symm) x))
    (le_of_not_gt (never f g hf hg hc x))

private theorem block_distinct : ∀ i j k l : Slot,
    block i j = block k l → i = k ∧ j = l := by decide

theorem kind_eq_of_counts (p q : PositionedPairing n) (sp : Separate p) (sq : Separate q)
    (pp : Audit.BluePlanar p.val.partner p.val.blue) (pq : Audit.BluePlanar q.val.partner q.val.blue)
    (hc : blueMultiplicity p = blueMultiplicity q) : kind p = kind q := by
  have he := monotone_counts_unique _ _ (blockLabel_monotone p sp pp) (blockLabel_monotone q sq pq)
    (threshold_counts p q sp sq hc)
  funext x
  obtain ⟨h1,h2⟩ := block_distinct _ _ _ _ (congrFun he x)
  exact Prod.ext h1 h2

private theorem blue_of_kind (p : PositionedPairing n) (sp : Separate p) (x : Dart n) :
    x ∈ p.val.blue ↔ (kind p x).1 ≠ (kind p x).2 := by
  by_cases hx : x ∈ p.val.blue
  · simp [kind,hx,sp x hx]
  · simp [kind,hx]

private theorem redPos_of_kind (p : PositionedPairing n) (sp : Separate p) (i : Slot) (x : Dart n) :
    kind p x = (i,i) ↔ x = redPos p i := by
  constructor
  · intro h
    have hr : x ∉ p.val.blue := fun hb => ((blue_of_kind p sp x).1 hb)
      ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    obtain ⟨j,rfl⟩ := (redPos_range p x).2 hr
    have hj : j = i := by simpa [kind,gap_redPos] using congrArg Prod.fst h
    rw [hj]
  · rintro rfl; simp [kind,redPos_red,gap_redPos]

private theorem parallel_reversed (p : PositionedPairing n) (plan : Audit.BluePlanar p.val.partner p.val.blue)
    {i j : Slot} (hij : i ≠ j) {x y : Dart n} (hxy : x < y)
    (hx : kind p x = (i,j)) (hy : kind p y = (i,j)) : p.val.partner y < p.val.partner x := by
  have hxB := blue_of_nondiag p hx hij
  have hyB := blue_of_nondiag p hy hij
  have nc := plan x hxB y hyB
  rw [kind_blue p hxB] at hx
  rw [kind_blue p hyB] at hy
  have x1 : gap p x = i := congrArg Prod.fst hx
  have x2 : gap p (p.val.partner x) = j := congrArg Prod.snd hx
  have y1 : gap p y = i := congrArg Prod.fst hy
  have y2 : gap p (p.val.partner y) = j := congrArg Prod.snd hy
  have ne : p.val.partner x ≠ p.val.partner y := p.val.partner.injective.ne hxy.ne
  by_contra h
  have hmate : p.val.partner x < p.val.partner y := lt_of_le_of_ne (le_of_not_gt h) ne
  change (p.val.partner x).val < (p.val.partner y).val at hmate
  change x.val < y.val at hxy
  simp only [Audit.Alternates,Audit.Between] at nc
  rcases lt_or_gt_of_ne hij with hij|hij
  · have a : y < p.val.partner x := gap_reflect_lt p (by simpa only [y1,x2] using hij)
    change y.val < (p.val.partner x).val at a
    omega
  · have a : p.val.partner y < x := gap_reflect_lt p (by simpa only [y2,x1] using hij)
    change (p.val.partner y).val < x.val at a
    omega

private noncomputable def reversedIso (p : PositionedPairing n) (plan : Audit.BluePlanar p.val.partner p.val.blue)
    (f : Dart n → Edge) (hf : kind p = f) (i j : Slot) (hij : i ≠ j) :
    {x : Dart n // f x = (i,j)} ≃o ({x : Dart n // f x = (j,i)})ᵒᵈ := by
  have flip (u v : Slot) (huv : u ≠ v) {x : Dart n} (h : f x = (u,v)) :
      f (p.val.partner x) = (v,u) := by
    rw [← hf] at h ⊢
    exact (kind_mate p (blue_of_nondiag p h huv)).trans (congrArg Prod.swap h)
  let e : {x : Dart n // f x = (i,j)} ≃ ({x : Dart n // f x = (j,i)})ᵒᵈ := {
    toFun := fun x => ⟨p.val.partner x.val,flip _ _ hij x.property⟩
    invFun := fun x => ⟨p.val.partner x.val,flip _ _ hij.symm x.property⟩
    left_inv := fun x => Subtype.ext (mate_twice _ _)
    right_inv := fun x => Subtype.ext (mate_twice _ _) }
  have mono : StrictMono e := by
    intro x y hxy
    exact parallel_reversed p plan hij hxy (hf ▸ x.property) (hf ▸ y.property)
  exact mono.orderIsoOfSurjective _ e.surjective

/-- The complete colored diagram is determined by its listed red partners and
the multiplicity of each blue gap pair. -/
theorem pairing_rigid (p q : PositionedPairing n) (sp : Separate p) (sq : Separate q)
    (pp : Audit.BluePlanar p.val.partner p.val.blue) (pq : Audit.BluePlanar q.val.partner q.val.blue)
    (hr : redMate p = redMate q) (hc : blueMultiplicity p = blueMultiplicity q) : p.val = q.val := by
  have hf := kind_eq_of_counts p q sp sq pp pq hc
  have hB : p.val.blue = q.val.blue := by
    ext x
    rw [blue_of_kind p sp, blue_of_kind q sq,hf]
  have hR (i : Slot) : redPos p i = redPos q i := by
    apply (redPos_of_kind q sq i _).1
    rw [← hf]
    exact (redPos_of_kind p sp i _).2 rfl
  have hP : p.val.partner = q.val.partner := by
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ p.val.blue
    · let i := (kind p x).1
      let j := (kind p x).2
      have hij : i ≠ j := (blue_of_kind p sp x).1 hx
      let f1 := reversedIso p pp (kind p) rfl i j hij
      let f2 := reversedIso q pq (kind p) hf.symm i j hij
      have ee : f1 = f2 := Subsingleton.elim _ _
      exact congrArg (fun e : {z : Dart n // kind p z = (i,j)} ≃o ({z : Dart n // kind p z = (j,i)})ᵒᵈ =>
        (e ⟨x,rfl⟩).val) ee
    · obtain ⟨i,rfl⟩ := (redPos_range p x).2 hx
      rw [← redPos_mate,hR i,← redPos_mate,hr,hR]
  cases p with | mk p pf pm pr =>
    cases q with | mk q qf qm qr =>
      cases p; cases q
      simpa using And.intro hP hB


end OMA.S_oeis_a006415.ChordProof

-- ChordProjection.lean
namespace OMA.S_oeis_a006415.ChordProof
open Equiv OMA.S_oeis_a006415.Audit
variable {N : ℕ}
theorem eqvGen_lift {α β : Type*} {E : α → α → Prop} {F : β → β → Prop}
    (f : α → β) (edge : ∀ x y, E x y → Relation.EqvGen F (f x) (f y))
    {x y : α} (path : Relation.EqvGen E x y) : Relation.EqvGen F (f x) (f y) := by
  induction path with
  | rel x y h => exact edge x y h
  | refl x => exact .refl _
  | symm x y h ih => exact .symm _ _ ih
  | trans x y z h k ih ij => exact .trans _ _ _ ih ij

private theorem cross_flip {a : Perm (Point N)} (inv : ∀ x, a (a x)=x) (p q : Point N) :
    Cross a (a p) q ↔ Cross a p q := by
  unfold Cross
  rw [inv]
  exact ⟨alternates_swap_left,alternates_swap_left⟩

private theorem cross_flip_right {a : Perm (Point N)} (inv : ∀ x, a (a x)=x) (p q : Point N) :
    Cross a p (a q) ↔ Cross a p q := by
  exact ⟨fun h => let l := (cross_flip inv q p).1 ⟨h.2,h.1⟩; ⟨l.2,l.1⟩,
         fun h => let l := (cross_flip inv q p).2 ⟨h.2,h.1⟩; ⟨l.2,l.1⟩⟩

/-- Selecting the smaller endpoint of every chord preserves and reflects all
paths, with the original partner bonds contracted to single vertices. -/
theorem projection_connected {V : Type*} (a : Perm (Point N)) (inv : ∀ x, a (a x)=x)
    (p : V → Point N) (inj : Function.Injective p) (small : ∀ v, p v < a (p v))
    (cover : ∀ x, ∃ v, x=p v ∨ x=a (p v)) (E : V → V → Prop)
    (edges : ∀ v w, Cross a (p v) (p w) ↔ E v w) :
    ChordConnected a ↔ ∀ v w, Relation.EqvGen E v w := by
  classical
  choose f hf using cover
  have canonical (x : Point N) : p (f x) = min x (a x) := by
    rcases hf x with h|h
    · conv_rhs => rw [h,min_eq_left (small _).le]
    · conv_rhs => rw [h,inv,min_eq_right (small _).le]
  have fp (v : V) : f (p v)=v := inj (by rw [canonical,min_eq_left (small _).le])
  have fa (x : Point N) : f (a x)=f x := inj (by rw [canonical,canonical,inv,min_comm])
  have crossOr (v w : V) (x y : Point N) (hx : x=p v ∨ x=a (p v))
      (hy : y=p w ∨ y=a (p w)) (h : Cross a x y) : E v w := by
    apply (edges v w).1
    rcases hx with h₁|h₁ <;> rcases hy with h₂|h₂ <;> subst x <;> subst y <;>
      simpa only [cross_flip inv,cross_flip_right inv] using h
  constructor
  · intro h v w
    have push (x y : Point N) (edge : Bond a x y) : Relation.EqvGen E (f x) (f y) := by
      rcases edge with e|e
      · subst y; rw [fa]; exact .refl _
      · exact .rel _ _ (crossOr _ _ _ _ (hf x) (hf y) e)
    simpa only [fp] using eqvGen_lift f push (h (p v) (p w))
  · intro h x y
    let A := Relation.EqvGen (Bond a)
    have pull (v w : V) (edge : E v w) : A (p v) (p w) :=
      .rel _ _ (.inr ((edges v w).2 edge))
    have start (z : Point N) : A z (p (f z)) := by
      rcases hf z with eq|eq
      · rw [eq]; rw [fp]; exact .refl _
      · exact .symm _ _ (.rel _ _ (.inl eq.symm))
    exact .trans _ _ _ (start x) (.trans _ _ _ (eqvGen_lift p pull (h _ _)) (.symm _ _ (start y)))


end OMA.S_oeis_a006415.ChordProof

-- ThreeRed.lean
namespace OMA.S_oeis_a006415.ChordProof
variable {R B : Type*}
def ExpandedAdj (red : R → R → Prop) (touch : R → B → Prop) :
    R ⊕ B → R ⊕ B → Prop
  | .inl r,.inl s => red r s
  | .inl r,.inr b => touch r b
  | .inr b,.inl r => touch r b
  | .inr _,.inr _ => False

def Joined3 (red : R → R → Prop) (touch : R → B → Prop) : Prop :=
  (∀ b, ∃ r, touch r b) ∧
  ∀ r, ∃ s, r ≠ s ∧ (red r s ∨ ∃ b, touch r b ∧ touch s b)

theorem three_red_compression [Fintype R] (three : Fintype.card R=3)
    (red : R → R → Prop) (symm : ∀ {r s}, red r s → red s r) (touch : R → B → Prop) :
    (∀ x y, Relation.EqvGen (ExpandedAdj red touch) x y) ↔ Joined3 red touch := by
  classical
  have : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let A := Relation.EqvGen (ExpandedAdj red touch)
  let rr := fun r s => red r s ∨ ∃ b, touch r b ∧ touch s b
  have connect {r s : R} (h : rr r s) : A (.inl r) (.inl s) := by
    rcases h with e | ⟨b,p,q⟩
    · exact .rel _ _ e
    · have h₁ : A (.inl r) (.inr b) := .rel _ _ p
      have h₂ : A (.inr b) (.inl s) := .rel _ _ q
      exact .trans _ _ _ h₁ h₂
  constructor
  · intro all
    constructor
    · intro b
      by_contra! none
      let S := fun z : R ⊕ B => z = .inr b
      have hs (x y : R ⊕ B) (h : ExpandedAdj red touch x y) : S x ↔ S y := by
        cases x with
        | inl r =>
          cases y with
          | inl s => simp [S]
          | inr v =>
            simp only [S,Sum.inl_ne_inr,false_iff,Sum.inr.injEq]
            rintro rfl; exact none r h
        | inr v =>
          cases y with
          | inl r =>
            simp only [S,Sum.inl_ne_inr,iff_false,Sum.inr.injEq]
            rintro rfl; exact none r h
          | inr t => exact h.elim
      obtain ⟨r⟩ := (inferInstance : Nonempty R)
      have bad := (equivGen_closed hs (all (.inr b) (.inl r))).1 (show S (.inr b) from rfl)
      cases bad
    · intro r
      by_contra! lonely
      have lm (s : R) (h : rr r s) : s=r := by
        by_contra ne
        obtain ⟨deny,cannot⟩ := lonely s (Ne.symm ne)
        rcases h with h|⟨b,h₁,h₂⟩
        · exact deny h
        · exact cannot b h₁ h₂
      let side : R ⊕ B → Prop := Sum.elim (·=r) (touch r)
      have stable (x y : R ⊕ B) (h : ExpandedAdj red touch x y) : side x ↔ side y := by
        cases x with
        | inl u =>
          cases y with
          | inl v =>
            change u=r ↔ v=r
            exact ⟨fun eq => lm v (.inl (eq ▸ h)),fun eq => lm u (.inl (eq ▸ symm h))⟩
          | inr b =>
            change u=r ↔ touch r b
            exact ⟨fun eq => eq ▸ h,fun a => lm u (.inr ⟨b,a,h⟩)⟩
        | inr b =>
          cases y with
          | inl v =>
            change touch r b ↔ v=r
            exact ⟨fun a => lm v (.inr ⟨b,a,h⟩),fun eq => eq ▸ h⟩
          | inr t => exact h.elim
      obtain ⟨s,ne⟩ := exists_ne r
      exact ne ((equivGen_closed stable (all (.inl r) (.inl s))).1 rfl)
  · rintro ⟨blue,redn⟩
    have total (r s : R) : A (.inl r) (.inl s) := by
      by_contra no
      obtain ⟨t,rt,ert⟩ := redn r
      obtain ⟨w,sw,esw⟩ := redn s
      have ct := connect ert
      have cw := connect esw
      have rs : r≠s := by rintro rfl; exact no (.refl _)
      have rw' : r≠w := by rintro rfl; exact no (.symm _ _ cw)
      have ts : t≠s := by rintro rfl; exact no ct
      have tw : t≠w := by rintro rfl; exact no (.trans _ _ _ ct (.symm _ _ cw))
      have four : ({r,t,s,w} : Finset R).card=4 := by simp [rt,rs,rw',ts,tw,sw]
      have bound := Finset.card_le_univ ({r,t,s,w} : Finset R)
      omega
    have attach (x : R⊕B) : ∃ r, A x (.inl r) := by
      cases x with
      | inl r => exact ⟨r,.refl _⟩
      | inr b => obtain ⟨r,h⟩ := blue b; exact ⟨r,.rel _ _ h⟩
    intro x y
    obtain ⟨r,xr⟩ := attach x
    obtain ⟨s,ys⟩ := attach y
    exact .trans _ _ _ xr (.trans _ _ _ (total r s) (.symm _ _ ys))


end OMA.S_oeis_a006415.ChordProof

-- ExpansionInjective.lean
namespace OMA.S_oeis_a006415.SixSlots
open ChordProof

abbrev BlueStarters {n : Nat} (p : PositionedPairing n) (e : Edge) :=
  {z : Dart n // z ∈ p.val.blue ∧ gap p z = e.1 ∧ gap p (p.val.partner z) = e.2}

noncomputable def readWeight {n : Nat} (p : PositionedPairing n) (e : Edge) : Nat :=
  if e.1 < e.2 then Nat.card (BlueStarters p e) else 0

abbrev InFiber {n : Nat} (w : WeightedSupport n) (e : Edge) :=
  {c : CopyOf w // c.1.val = e}

noncomputable def starterEquiv {n : Nat} (w : WeightedSupport n) (e : Edge) (oe : e.1 < e.2) :
    InFiber w e ≃ BlueStarters (positioned w) e := by
  let f (t : InFiber w e) : BlueStarters (positioned w) e := ⟨contourNumbering w (.inr (t.val,false)),by
    refine ⟨(blue_index _ _).2 rfl, ?_, ?_⟩
    · rw [gap_generated]
      exact congrArg Prod.fst t.prop
    · change gap (positioned w) (geometricPartner w _) = e.2
      rw [partner_index, gap_generated]
      exact congrArg Prod.snd t.prop⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have h₁ := (contourNumbering w).injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg Prod.fst (Sum.inr.inj h₁))
  · rintro ⟨z,hz,ha,hb⟩
    obtain ⟨p,rfl⟩ := (contourNumbering w).surjective z
    change contourNumbering w p ∈ geometricBlue w at hz
    rw [blue_index] at hz
    change gap (positioned w) (geometricPartner w _) = _ at hb
    rw [partner_index,gap_generated] at hb
    rw [gap_generated] at ha
    rcases p with r|⟨c,t⟩
    · simp at hz
    · cases t
      · exact ⟨⟨c,Prod.ext ha hb⟩,rfl⟩
      · have hc := (occupied_rules _).1 _ c.1.prop
        change c.1.val.2 = e.1 at ha
        change c.1.val.1 = e.2 at hb
        rw [ha,hb] at hc
        exact (lt_asymm oe hc).elim

private theorem fiber_count {n : Nat} (w : WeightedSupport n) (e : Edge) :
    Nat.card (InFiber w e) = weightAt w e := by
  by_cases he : e ∈ occupied w.2.1
  · let a : occupied w.2.1 := ⟨e,he⟩
    have hf (c : CopyOf w) : c.1.val = e ↔ c.1 = a := by exact ⟨fun x => Subtype.ext x, fun x => congrArg Subtype.val x⟩
    rw [Nat.card_congr ((Equiv.subtypeEquivRight hf).trans (Equiv.sigmaSubtype a))]
    simp [weightAt,he,a]
  · have : IsEmpty (InFiber w e) := ⟨fun t => he (t.prop ▸ t.val.1.prop)⟩
    simp [weightAt, he]

theorem readWeight_generated {n : Nat} (w : WeightedSupport n) (e : Edge) :
    readWeight (positioned w) e = weightAt w e := by
  by_cases he : e.1 < e.2
  · rw [readWeight, if_pos he, ← Nat.card_congr (starterEquiv w e he), fiber_count]
  · have h : e ∉ occupied w.2.1 := fun h => he ((occupied_rules _).1 _ h)
    simp [readWeight,he,weightAt,h]

private theorem redPattern_mem {n : Nat} (w : WeightedSupport n) : redPattern w ∈ reds := by
  have h := w.2.1.2.1.prop
  simp only [diagonalEntries, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r,hr,b,_,he⟩ := h
  have h₁ : r = redPattern w := congrArg Prod.fst he
  exact h₁ ▸ (List.mem_filter.mp hr).1

private theorem redLists_unique :
    ∀ r s : reds.toFinset, (∀ i, pairMate r.val i = pairMate s.val i) → r=s := by decide

private theorem positioned_ext {n} (p q : PositionedPairing n) (h : p.val = q.val) : p = q := by
  cases p with | mk p hp hc hr =>
    cases q with | mk q hq hn hs =>
      cases h
      rfl

theorem toColoredPairing_injective (n : Nat) : Function.Injective (@toColoredPairing n) := by
  intro u v h
  have hp : positioned u = positioned v := positioned_ext _ _ h
  apply weighted_ext
  · have hh : ∀ i, pairMate (redPattern u) i = pairMate (redPattern v) i := by
      intro i
      rw [← redMate_generated, ← redMate_generated, hp]
    exact congrArg Subtype.val (redLists_unique
      ⟨_, List.mem_toFinset.mpr (redPattern_mem u)⟩
      ⟨_, List.mem_toFinset.mpr (redPattern_mem v)⟩ hh)
  · funext e
    rw [← readWeight_generated, ← readWeight_generated, hp]

end OMA.S_oeis_a006415.SixSlots

-- ReadCopies.lean
namespace OMA.S_oeis_a006415.ChordProof
open SixSlots

private def additional {k : ℕ} (count : Fin k → ℕ) : Multiset (Fin k) :=
  ∑ i : Fin k, Multiset.replicate (count i-1) i

private theorem additional_card {n k : ℕ} (count : Fin k → ℕ) (hp : ∀ i, 0 < count i)
    (hs : ∑ i, count i = n) : (additional count).card + k = n := by
  rw [additional, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  have h : ∑ i : Fin k, ((count i-1)+1) = ∑ i, count i :=
    Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hp i))
  simpa [Finset.sum_add_distrib,hs] using h

private theorem additional_count {k : ℕ} (count : Fin k → ℕ) (i : Fin k) :
    (additional count).count i = count i-1 := by
  simp [additional,Multiset.count_sum',Multiset.count_replicate]

def copiesFrom {n k : ℕ} (count : Fin k → ℕ) (hp : ∀ i, 0 < count i) (hs : ∑ i, count i = n) :
    Copies n k := by
  have hcard := additional_card count hp hs
  have hk : k ≤ n := by omega
  unfold Copies
  rw [if_pos hk]
  exact ⟨additional count,by omega⟩

theorem copiesFrom_read {n k : ℕ} (count : Fin k → ℕ) (hp : ∀ i, 0 < count i)
    (hs : ∑ i, count i = n) (i : Fin k) :
    multiplicity (copiesFrom count hp hs) i = count i := by
  have hcard := additional_card count hp hs
  have hk : k ≤ n := by omega
  have h : (extras (copiesFrom count hp hs)).toMultiset = additional count := by
    simp [extras,copiesFrom,hk]
    let z : Sym (Fin k) (n-k) := ⟨additional count,by omega⟩
    refine congrArg (fun t : Sym (Fin k) (n-k) => t.toMultiset) (a₂ := z) ?_
    apply eq_of_heq
    exact (cast_heq _ _).trans (cast_heq _ _)
  rw [SixSlots.multiplicity,h,additional_count]
  have := hp i
  omega

variable {n : ℕ} {k : Fin 10}
private def countAt (p : PositionedPairing n) (s : Shape k) (i : Fin k) : ℕ :=
  blueMultiplicity p ((indexOccupied s) i).val

private theorem countAt_pos (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p)
    (i : Fin k) : 0 < countAt p s i := by
  apply (mem_blueSupport _ _).1
  rw [← ho]
  exact ((indexOccupied s) i).property

private theorem countAt_sum (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p) :
    ∑ i, countAt p s i = n := by
  unfold countAt
  rw [(indexOccupied s).sum_comp (fun e => blueMultiplicity p e.val), Finset.sum_coe_sort]
  rw [ho,blueMultiplicity_sum]

def weightFromShape (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p) :
    WeightedSupport n :=
  ⟨k,s,copiesFrom (countAt p s) (countAt_pos p s ho) (countAt_sum p s ho)⟩

theorem weightFromShape_red (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p) :
    redPattern (weightFromShape p s ho) = s.2.1.val.1 := rfl

theorem weightFromShape_counts (p : PositionedPairing n) (s : Shape k) (ho : occupied s = blueSupport p) :
    weightAt (weightFromShape p s ho) = blueMultiplicity p := by
  funext e
  by_cases he : e ∈ occupied s
  · change (if h : e ∈ occupied s then _ else 0) = _
    rw [dif_pos he]
    change SixSlots.multiplicity (copiesFrom (countAt p s) (countAt_pos p s ho) (countAt_sum p s ho)) ((indexOccupied s).symm ⟨e,he⟩) = _
    rw [copiesFrom_read]
    simp [countAt]
  · change (if h : e ∈ occupied s then _ else 0) = _
    rw [dif_neg he]
    have hz : ¬0 < blueMultiplicity p e := fun h => he (ho ▸ (mem_blueSupport p e).2 h)
    omega

end OMA.S_oeis_a006415.ChordProof

-- GapJoined.lean
namespace OMA.S_oeis_a006415.ChordProof
open Equiv OMA.S_oeis_a006415.Audit OMA.S_oeis_a006415.SixSlots
variable {n : ℕ}

private theorem packing : ∀ r : reds.toFinset,
    r.val.toFinset.card=3 ∧
    (∀ e : Edge, e∈r.val → e.1<e.2 ∧ pairMate r.val e.1 = e.2) ∧
    (∀ i : Slot, ∃ e : Edge, e∈r.val ∧ (e.1=i ∨ e.2=i)) := by decide

private abbrev RedNode (p : PositionedPairing n) := ↥(redList p).val.toFinset
private abbrev BlueNode (p : PositionedPairing n) := ↥(blueReps p)

private def dartPick (p : PositionedPairing n) : RedNode p ⊕ BlueNode p → Dart n :=
  Sum.elim (fun r => redPos p r.val.1) (fun b => b.val)

private theorem red_ordered (p : PositionedPairing n) (r : RedNode p) :
    r.val.1 < r.val.2 ∧ redMate p r.val.1 = r.val.2 := by
  rw [← redList_mate]
  exact (packing (redList p)).2.1 r.val (List.mem_toFinset.mp r.property)

private theorem dartPick_injective (p : PositionedPairing n) : Function.Injective (dartPick p) := by
  rintro (r|b) (s|t) eq
  · have h : r.val.1=s.val.1 := (redPos_strict p).injective eq
    have h' : r.val.2=s.val.2 :=
      (red_ordered p r).2.symm.trans ((congrArg (redMate p) h).trans (red_ordered p s).2)
    exact congrArg Sum.inl (Subtype.ext (Prod.ext h h'))
  · have bt := (Finset.mem_filter.mp t.property).1
    change redPos p r.val.1 = t.val at eq
    exact (redPos_red p r.val.1 (eq.symm ▸ bt)).elim
  · have bb := (Finset.mem_filter.mp b.property).1
    change b.val = redPos p s.val.1 at eq
    exact (redPos_red p s.val.1 (eq ▸ bb)).elim
  · exact congrArg Sum.inr (Subtype.ext eq)

private theorem dartPick_lt (p : PositionedPairing n) (v : RedNode p ⊕ BlueNode p) :
    dartPick p v < p.val.partner (dartPick p v) := by
  cases v with
  | inl r =>
    change redPos p r.val.1 < p.val.partner (redPos p r.val.1)
    rw [← redPos_mate,(red_ordered p r).2]
    exact redPos_strict p (red_ordered p r).1
  | inr b => exact (Finset.mem_filter.mp b.property).2

private theorem dartPick_cover (p : PositionedPairing n) (x : Dart n) :
    ∃ v, x=dartPick p v ∨ x=p.val.partner (dartPick p v) := by
  classical
  have ai (z : Dart n) : p.val.partner (p.val.partner z)=z :=
    congrArg (fun (a : Perm (Dart n)) => a z) p.val.invol
  by_cases xt : x∈p.val.blue
  · by_cases sm : x < p.val.partner x
    · exact ⟨.inr ⟨x,Finset.mem_filter.mpr ⟨xt,sm⟩⟩,.inl rfl⟩
    · have lt := lt_of_le_of_ne (le_of_not_gt sm) (p.free x)
      have mem : p.val.partner x ∈ blueReps p :=
        Finset.mem_filter.mpr ⟨(p.val.stable x).1 xt,by simpa [ai] using lt⟩
      exact ⟨.inr ⟨_,mem⟩,.inr (ai x).symm⟩
  · obtain ⟨i,rfl⟩ := (redPos_range p x).2 xt
    obtain ⟨e,em,lo|hi⟩ := (packing (redList p)).2.2 i
    · exact ⟨.inl ⟨e,List.mem_toFinset.mpr em⟩,.inl (congrArg (redPos p) lo.symm)⟩
    · let r : RedNode p := ⟨e,List.mem_toFinset.mpr em⟩
      refine ⟨.inl r,.inr ?_⟩
      change redPos p i = p.val.partner (redPos p e.1)
      rw [← redPos_mate,← hi]
      exact congrArg (redPos p) (red_ordered p r).2.symm

private def Rtouch (p : PositionedPairing n) (r : RedNode p) (b : BlueNode p) : Prop :=
  meets r.val (blueType p b.val)=true
private def Rcross (p : PositionedPairing n) (r s : RedNode p) : Prop := cross r.val s.val=true

private theorem dartPick_adj (p : PositionedPairing n) (plan : BluePlanar p.val.partner p.val.blue)
    (v w : RedNode p ⊕ BlueNode p) :
    Cross (N:=2*(n+2)+1) p.val.partner (dartPick p v) (dartPick p w) ↔
      ExpandedAdj (Rcross p) (Rtouch p) v w := by
  have joint (r : RedNode p) (b : BlueNode p) :
      Cross (N:=2*(n+2)+1) p.val.partner b.val (redPos p r.val.1) ↔ Rtouch p r b := by
    change Alternates _ _ _ (p.val.partner (redPos p r.val.1)).val ↔ _
    rw [← redPos_mate,(red_ordered p r).2]
    obtain ⟨bt,lt⟩ := Finset.mem_filter.mp b.property
    exact blue_red_iff_meets p bt ((p.val.stable _).1 bt) lt.le _ _
  cases v with
  | inl r =>
    cases w with
    | inl s =>
      change Alternates _ (p.val.partner (redPos p r.val.1)).val _
        (p.val.partner (redPos p s.val.1)).val ↔ _
      rw [← redPos_mate,← redPos_mate,(red_ordered p r).2,(red_ordered p s).2]
      exact red_red_iff_cross p (red_ordered p r).1 (red_ordered p s).1
    | inr b => exact ⟨fun h => (joint r b).1 ⟨h.2,h.1⟩,
        fun h => let a := (joint r b).2 h; ⟨a.2,a.1⟩⟩
  | inr b =>
    cases w with
    | inl r => exact joint r b
    | inr t =>
      exact ⟨fun h => plan _ (Finset.mem_filter.mp b.property).1 _
        (Finset.mem_filter.mp t.property).1 h,False.elim⟩

/-- Boolean support connectivity, with each occupied type listed once or more,
is exactly connectivity of the full matching's dart-level chord graph. -/
theorem joined_iff_chordConnected (p : PositionedPairing n)
    (plan : BluePlanar p.val.partner p.val.blue) (B : List Edge)
    (supp : B.toFinset = blueSupport p) :
    joined (redList p).val B = true ↔ ChordConnected (N:=2*(n+2)+1) p.val.partner := by
  classical
  have ai (z : Dart n) : p.val.partner (p.val.partner z)=z :=
    congrArg (fun (a : Perm (Dart n)) => a z) p.val.invol
  have count : Fintype.card (RedNode p)=3 := by
    rw [Fintype.card_coe]; exact (packing (redList p)).1
  have sym {r s : RedNode p} (h : Rcross p r s) : Rcross p s r := by
    simpa [Rcross,cross,Bool.or_comm] using h
  rw [projection_connected _ ai (dartPick p) (dartPick_injective p) (dartPick_lt p)
    (dartPick_cover p) _ (dartPick_adj p plan),three_red_compression count _ sym]
  have bmem (e : Edge) : e∈B ↔ ∃ b : BlueNode p, blueType p b.val=e := by
    rw [← List.mem_toFinset,supp,blueSupport,Finset.mem_image]
    exact ⟨fun ⟨x,mem,h⟩ => ⟨⟨x,mem⟩,h⟩,fun ⟨b,h⟩ => ⟨b.val,b.property,h⟩⟩
  have rmem (e : Edge) : e∈(redList p).val ↔ ∃ r : RedNode p, r.val=e := by
    exact ⟨fun e => ⟨⟨_,List.mem_toFinset.mpr e⟩,rfl⟩,fun ⟨r,h⟩ => h ▸ List.mem_toFinset.mp r.property⟩
  simp only [joined,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨cover,link⟩
    constructor
    · intro b
      obtain ⟨e,hm,mt⟩ := cover _ ((bmem _).2 ⟨b,rfl⟩)
      exact ⟨⟨e,List.mem_toFinset.mpr hm⟩,mt⟩
    · intro r
      obtain ⟨s,sm,ne,edge|⟨b,bm,br,bs⟩⟩ := link r.val (List.mem_toFinset.mp r.property)
      · exact ⟨⟨s,List.mem_toFinset.mpr sm⟩,fun eq => ne (congrArg Subtype.val eq),.inl edge⟩
      · obtain ⟨t,rfl⟩ := (bmem _).1 bm
        exact ⟨⟨s,List.mem_toFinset.mpr sm⟩,fun eq => ne (congrArg Subtype.val eq),.inr ⟨t,br,bs⟩⟩
  · rintro ⟨cover,link⟩
    constructor
    · intro b bm
      obtain ⟨t,rfl⟩ := (bmem _).1 bm
      obtain ⟨r,h⟩ := cover t
      exact ⟨r.val,List.mem_toFinset.mp r.property,h⟩
    · intro r rm
      obtain ⟨s,ne,edge|⟨t,rt,st⟩⟩ := link ⟨r,List.mem_toFinset.mpr rm⟩
      · exact ⟨s.val,List.mem_toFinset.mp s.property,fun eq => ne (Subtype.ext eq),.inl edge⟩
      · exact ⟨s.val,List.mem_toFinset.mp s.property,fun eq => ne (Subtype.ext eq),
          .inr ⟨_,(bmem _).2 ⟨t,rfl⟩,rt,st⟩⟩

theorem support_strict (p : PositionedPairing n) (plan : BluePlanar p.val.partner p.val.blue)
    (conn : ChordConnected (N:=2*(n+2)+1) p.val.partner) (e : Edge) (he : e∈blueSupport p) :
    e.1<e.2 := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  exact lt_of_le_of_ne (blueType_ordered p hx) (distinct_blue_gaps p plan conn (Finset.mem_filter.mp hx).1)

theorem support_noninterleaving (p : PositionedPairing n) (plan : BluePlanar p.val.partner p.val.blue)
    {e f : Edge} (he : e∈blueSupport p) (hf : f∈blueSupport p) : cross e f=false := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
  apply Bool.eq_false_iff.mpr
  intro c
  exact plan x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    (coarse_cross_forces_cross p c)



end OMA.S_oeis_a006415.ChordProof

-- GeneratedGeometry.lean
namespace OMA.S_oeis_a006415.SixSlots
open ChordProof

theorem ends_increasing {n : Nat} (w : WeightedSupport n) (c : CopyOf w) :
    (indexedEnds w c).1 < (indexedEnds w c).2 :=
  (numbering_lt _ _ _).mpr (Or.inl (block_order c.1.val ((occupied_rules _).1 _ c.1.prop)))

private theorem orient_cross (a b c d : Nat) (u v : Bool) (ab : a<b) (cd : c<d)
    (h : Audit.Alternates (if u then b else a) (if u then a else b)
      (if v then d else c) (if v then c else d)) :
    a<c ∧ c<b ∧ b<d ∨ c<a ∧ a<d ∧ d<b := by
  cases u <;> cases v <;> simp [Audit.Alternates, Audit.Between] at h <;> omega

theorem generated_planar {n : Nat} (w : WeightedSupport n) :
    Audit.BluePlanar (positioned w).val.partner (positioned w).val.blue := by
  intro x hx y hy hc
  obtain ⟨⟨c,u⟩,h₁⟩ := (blueCopyEquiv w).surjective ⟨x,hx⟩
  obtain ⟨⟨d,v⟩,h₂⟩ := (blueCopyEquiv w).surjective ⟨y,hy⟩
  have xx : contourNumbering w (.inr (c,u)) = x := congrArg Subtype.val h₁
  have yy : contourNumbering w (.inr (d,v)) = y := congrArg Subtype.val h₂
  subst x; subst y
  change Audit.Alternates _ (geometricPartner w _).val _ (geometricPartner w _).val at hc
  rw [partner_index,partner_index] at hc
  apply numbered_blue_noncrossing w c d
  apply orient_cross _ _ _ _ u v (ends_increasing w c) (ends_increasing w d)
  cases u <;> cases v <;> exact hc

private theorem occurrence {n} (w : WeightedSupport n) (c : CopyOf w) (t : Bool) :
    blueType (positioned w) (contourNumbering w (.inr (c,t))) =
      if t then (c.1.val.2,c.1.val.1) else c.1.val := by
  unfold blueType
  change (_,gap _ (geometricPartner w _)) = _
  rw [partner_index,gap_generated,gap_generated]
  cases t <;> rfl

theorem support_generated {n : Nat} (w : WeightedSupport n) :
    blueSupport (positioned w) = occupied w.2.1 := by
  ext e
  constructor
  · rintro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨c,t⟩,he⟩ := (blueCopyEquiv w).surjective ⟨z,hb⟩
    have h₁ : contourNumbering w (.inr (c,t)) = z := congrArg Subtype.val he
    subst z
    rw [occurrence]
    change _ < geometricPartner w _ at hl
    rw [partner_index] at hl
    cases t
    · exact c.1.prop
    · exact (lt_asymm (ends_increasing w c) hl).elim
  · intro he
    let a : occupied w.2.1 := ⟨e,he⟩
    let c : CopyOf w := ⟨a,⟨0,edgeMultiplicity_pos w a⟩⟩
    apply Finset.mem_image.mpr
    refine ⟨contourNumbering w (.inr (c,false)), Finset.mem_filter.mpr ⟨(blue_index _ _).2 rfl,?_⟩,?_⟩
    · change _ < geometricPartner w _
      rw [partner_index]
      exact ends_increasing w c
    · rw [occurrence]
      rfl

private theorem geomFacts {n : Nat} (w : WeightedSupport n) :
    redPattern w ∈ torusReds ∧ joined (redPattern w) w.2.1.2.1.val.2 = true := by
  have h := w.2.1.2.1.prop
  simp only [diagonalEntries,List.mem_toFinset,List.mem_flatMap,List.mem_map,
    List.mem_filter,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨r,hr,b,⟨_,_,hjoin⟩,he⟩ := h
  have h₁ : r = redPattern w := congrArg Prod.fst he
  have h₂ : b = w.2.1.2.1.val.2 := congrArg Prod.snd he
  exact ⟨h₁ ▸ hr,h₁ ▸ h₂ ▸ hjoin⟩

theorem faces_generated {n : Nat} (w : WeightedSupport n) :
    cycles ((toColoredPairing w).decode.rotation * (toColoredPairing w).partner) = 2 := by
  change cycles ((positioned w).val.decode.rotation * (positioned w).val.partner) = 2
  rw [faces_of_mate (positioned w) (redPattern w) (redMate_generated w)]
  exact beq_iff_eq.mp (List.mem_filter.mp (geomFacts w).1).2

theorem redList_generated {n : Nat} (w : WeightedSupport n) :
    (redList (positioned w)).val = redPattern w := by
  let r : reds.toFinset := ⟨_,List.mem_toFinset.mpr (List.mem_filter.mp (geomFacts w).1).1⟩
  exact congrArg Subtype.val ((representative_of_mate _ (redMate_involutive (positioned w)) (redMate_ne _)).unique (y₁ := redList _) (y₂ := r) (redList_mate _) (fun i => (redMate_generated w i).symm))

noncomputable def allSupportEdges {n : Nat} (w : WeightedSupport n) : List Edge :=
  w.2.1.2.1.val.2 ++ w.2.1.2.2.val.toList

theorem allSupportEdges_set {n : Nat} (w : WeightedSupport n) :
    (allSupportEdges w).toFinset = blueSupport (positioned w) := by
  rw [support_generated]
  simp [allSupportEdges, occupied]

private theorem joined_append (r b t : List Edge) (h : joined r b = true)
    (ht : ∀ f∈t, (r.any fun e => meets e f) = true) : joined r (b++t) = true := by
  simp only [joined,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,List.mem_append] at *
  grind

set_option maxRecDepth 100000 in
private theorem side_hits : ∀ r : torusReds.toFinset, ∀ e : hexSides,
    (r.val.any fun f => meets f e.val) = true := by decide

theorem joined_generated {n : Nat} (w : WeightedSupport n) :
    joined (redList (positioned w)).val (allSupportEdges w) = true := by
  rw [redList_generated]
  apply joined_append _ _ _ (geomFacts w).2
  intro f hf
  have hs := (Finset.mem_powersetCard.mp w.2.1.2.2.prop).1 (Finset.mem_toList.mp hf)
  exact side_hits ⟨_,List.mem_toFinset.mpr (geomFacts w).1⟩ ⟨f,hs⟩

end OMA.S_oeis_a006415.SixSlots

-- SideRemoval.lean
namespace OMA.S_oeis_a006415.ChordProof
open OMA.S_oeis_a006415.SixSlots

private theorem sideTouch : ∀ r : reds.toFinset, ∀ b : Edge, b.1 < b.2 →
    boundary b = true → (∃ e : Edge, e∈r.val ∧ meets e b = true) ∧
    ∀ e f : Edge, e∈r.val → f∈r.val → meets e b = true → meets f b = true → e=f := by
  intro r b sorted side
  have inEdges : b ∈ edges := by
    rcases b with ⟨x,y⟩
    simp [edges,slots,sorted]
  have hAll := List.all_eq_true.mp red_geometry.2.2.2.1 r.val (List.mem_toFinset.mp r.property)
  have h := List.all_eq_true.mp hAll b (List.mem_filter.mpr ⟨inEdges,side⟩)
  simp only [beq_iff_eq] at h
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp h
  have mem (q : Edge) : (q∈r.val ∧ meets q b = true) ↔ q=e := by
    calc
      _ ↔ q ∈ r.val.filter (fun f => meets f b) := List.mem_filter.symm
      _ ↔ q=e := by rw [he]; simp
  exact ⟨⟨e,(mem e).2 rfl⟩, fun f g fm gm hf hg =>
    ((mem f).1 ⟨fm,hf⟩).trans ((mem g).1 ⟨gm,hg⟩).symm⟩

theorem joined_congr_set (r a b : List Edge) (h : a.toFinset = b.toFinset) :
    joined r a = true ↔ joined r b = true := by
  have eq (x : Edge) : x∈a ↔ x∈b := by rw [← List.mem_toFinset, h,List.mem_toFinset]
  simp only [joined,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,bne_iff_ne]
  simp_rw [eq]

/-- Polygon sides have one red neighbor each; removing them preserves and
reflects the exact finite census predicate, independent of the genus. -/
theorem joined_remove_boundary (r : reds.toFinset) (B : List Edge)
    (sorted : ∀ e∈B, e.1<e.2) :
    joined r.val (B.filter fun e => !boundary e) = true ↔ joined r.val B = true := by
  simp only [joined,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,bne_iff_ne,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨cover,connect⟩
    constructor
    · intro e em
      cases h : boundary e with
      | false => exact cover _ ⟨em,h⟩
      | true => exact (sideTouch r e (sorted _ em) h).1
    · intro e em
      obtain ⟨f,fm,ne,edge|⟨b,bm,t,u⟩⟩ := connect e em
      · exact ⟨f,fm,ne,.inl edge⟩
      · exact ⟨f,fm,ne,.inr ⟨b,bm.1,t,u⟩⟩
  · rintro ⟨cover,connect⟩
    constructor
    · intro e em; exact cover e em.1
    · intro e em
      obtain ⟨f,fm,ne,edge|⟨b,bm,t,u⟩⟩ := connect e em
      · exact ⟨f,fm,ne,.inl edge⟩
      · have diag : boundary b = false := by
          cases h : boundary b with
          | false => rfl
          | true => exact (ne ((sideTouch r b (sorted _ bm) h).2 e f em fm t u)).elim
        exact ⟨f,fm,ne,.inr ⟨b,⟨bm,diag⟩,t,u⟩⟩


end OMA.S_oeis_a006415.ChordProof

-- ValidSupport.lean
namespace OMA.S_oeis_a006415.SixSlots
open Equiv ChordProof Audit

theorem valid_of_crossing_connected {n : Nat} (w : WeightedSupport n)
    (H : ChordConnected (N:=2*(n+2)+1) (toColoredPairing w).partner) :
    (toColoredPairing w).decode.Valid := by
  let p := toColoredPairing w
  let a := p.partner
  let T := p.blue
  let b := partialPartner a T p.invol p.stable
  let r := finRotate (2*(n+3))*b
  have ai (z : Dart n) : a (a z)=z := congrArg (fun (t : Perm (Dart n)) => t z) p.invol
  have hb (z : Dart n) : b z = if z∈T then a z else z := rfl
  have hb₂ (z : Dart n) : b (b z)=z := by
    by_cases ht : z∈T
    · have hat : a z ∈ T := (p.stable z).mp ht
      simp [hb,ht,hat,ai]
    · simp [hb,ht]
  have hT : connected r a T := contour_tree_connected a b T ai p.stable hb
  have hU : connected r a Finset.univ := by
    intro x y
    refine Relation.ReflTransGen.mono (r := fun i j => r i=j ∨ i∈T ∧ a i=j) (p := fun i j => r i=j ∨ i∈(Finset.univ : Finset (Dart n)) ∧ a i=j) ?_ x y (hT x y)
    rintro i j (h|⟨_,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_univ _,h⟩
  have hs := twice_smallEnds a T ai (expanded_partner_fixedpoint_free w) p.stable
  have hn : (smallEnds a T).card = n := by
    have hcard : T.card=2*n := blue_card w
    omega
  have hv := planar_blue_vertex_count a b T ai (expanded_partner_fixedpoint_free w)
    p.stable hb (generated_planar w)
  rw [hn] at hv
  have hsplit : SplitSafe r a := by
    apply (splitSafe_iff_chordConnected (N:=2*(n+2)+1) r a b (Equiv.refl _) a
      (fun _ => rfl) (fun z => by change finRotate _ (b (b z)) = finRotate _ z; rw [hb₂])
      hU hb₂ (fun z => by by_cases h : z∈T <;> simp [hb,h])).mpr
    exact H
  exact ⟨p.invol,expanded_partner_fixedpoint_free w,hv,faces_generated w,hU,hsplit,
    p.stable,blue_card w,hT⟩

end OMA.S_oeis_a006415.SixSlots

-- DiagramGeometry.lean
namespace OMA.S_oeis_a006415.ChordProof
open Equiv OMA.S_oeis_a006415.Audit OMA.S_oeis_a006415.SixSlots
variable {n : ℕ}

theorem diagram_geometry (d : RedDiagrams n) :
    BluePlanar d.val.partner d.val.blue ∧ ChordConnected (N:=2*(n+2)+1) d.val.partner := by
  let b := partialPartner d.val.partner d.val.blue d.val.invol d.val.stable
  let r := d.val.decode.rotation
  have hblue (z : Dart n) : b z=if z∈d.val.blue then d.val.partner z else z := rfl
  have inv (z : Dart n) : d.val.partner (d.val.partner z)=z :=
    congrArg (fun (p : Perm (Dart n)) => p z) d.val.invol
  have bi (z : Dart n) : b (b z)=z := by
    by_cases hz : z ∈ d.val.blue
    · simp [hblue,hz,(d.val.stable z).1 hz,inv]
    · simp [hblue,hz]
  have turn (z : Dart n) : (r*b) z = finRotate _ z := by
    change finRotate _ (b (b z)) = _
    rw [bi]
  have col (z : Dart n) : b z=z ∨ b z=d.val.partner z := by
    by_cases hz : z∈d.val.blue <;> simp [hblue,hz]
  have plan := valid_blue_planar d.val.decode d.property.1 (1 : Perm (Dart n)) turn
  have conn := (splitSafe_iff_chordConnected r d.val.partner b (Equiv.refl _)
      d.val.partner (fun _ => rfl) turn d.property.1.2.2.2.2.1 bi col).1 d.property.1.2.2.2.2.2.1
  exact ⟨by simpa [ColoredPairing.decode] using plan,conn⟩

theorem diagram_support_admissible (d : RedDiagrams n) :
    (∀e∈blueSupport d.positioned, e.1<e.2) ∧
    (∀e∈blueSupport d.positioned, ∀f∈blueSupport d.positioned,cross e f=false) ∧
    joined (redList d.positioned).val (blueSupport d.positioned).toList = true := by
  obtain ⟨plan,conn⟩ := diagram_geometry d
  exact ⟨support_strict _ plan conn,
    fun _ he _ hf => support_noninterleaving _ plan he hf,
    (joined_iff_chordConnected _ plan _ (by simp)).2 conn⟩



end OMA.S_oeis_a006415.ChordProof

-- RecoverShape.lean
namespace OMA.S_oeis_a006415.SixSlots
open ChordProof

private theorem side_iff : ∀ e : Edge, e.1 < e.2 → (e∈hexSides ↔ boundary e = true) := by decide

/-- Every edge-set configuration accepted by the geometric predicates really
    is one of the finite Shapes, with its given red pairing and support. -/
theorem shape_of_admissible (r : List Edge) (R : Finset Edge)
    (rt : r ∈ torusReds) (ord : ∀ e ∈ R, e.1 < e.2)
    (nc : ∀ e ∈ R, ∀ f ∈ R, cross e f = false)
    (con : joined r R.toList = true) :
    ∃ (k : Fin 10) (s : Shape k), occupied s = R ∧ s.2.1.val.1 = r := by
  apply shape_of_diagonal r R rt ord nc
  intro l hl
  let red : reds.toFinset := ⟨r,List.mem_toFinset.mpr (List.mem_filter.mp rt).1⟩
  have hsort : ∀ e∈R.toList, e.1<e.2 := fun e he => ord e (Finset.mem_toList.mp he)
  have hjoin := (joined_remove_boundary red R.toList hsort).mpr con
  apply (joined_congr_set r l (R.toList.filter fun e => !boundary e) ?_).mpr hjoin
  rw [hl]
  ext e
  simp only [Finset.mem_sdiff,List.mem_toFinset,List.mem_filter,Finset.mem_toList,
    Bool.not_eq_true']
  by_cases he : e∈R
  · simp [he,side_iff e (ord e he)]
  · simp [he]



end OMA.S_oeis_a006415.SixSlots

-- ForwardMap.lean
namespace OMA.S_oeis_a006415.SixSlots
open ChordProof

theorem expanded_valid {n : Nat} (w : WeightedSupport n) : (toColoredPairing w).decode.Valid :=
  valid_of_crossing_connected w ((joined_iff_chordConnected (positioned w) (generated_planar w)
     (allSupportEdges w) (allSupportEdges_set w)).mp (joined_generated w))

def expandedDiagram {n : Nat} (w : WeightedSupport n) : RedDiagrams n :=
  ⟨toColoredPairing w, expanded_valid w, root_red w⟩

theorem expandedDiagram_injective (n : Nat) : Function.Injective (@expandedDiagram n) :=
  fun _ _ h => toColoredPairing_injective n (congrArg Subtype.val h)

theorem support_le_diagrams (n : Nat) : Nat.card (WeightedSupport n) ≤ Nat.card (RedDiagrams n) := by
  let _ : Finite (RedDiagrams n) := Finite.of_equiv _ (redClassEquivDiagram n)
  exact Nat.card_le_card_of_injective _ (expandedDiagram_injective n)

theorem irvine_le_mapCount (n : Nat) : irvine n ≤ mapCount n := by
  have h := support_le_diagrams n
  rw [← Nat.card_congr (redClassEquivDiagram n)] at h
  have hm := Nat.mul_le_mul_left (2*n+6) h
  rw [weightedSupport_irvine] at hm
  have hr := red_root_ratio n
  nlinarith only [hm,hr]





end OMA.S_oeis_a006415.SixSlots

-- ReverseMap.lean
namespace OMA.S_oeis_a006415.ChordProof
open SixSlots

/-- The actual red matching and positive blue copy counts of an arbitrary
valid diagram occur in the checked finite weighted-support family. -/
theorem diagram_weight_exists {n : ℕ} (d : RedDiagrams n) :
    ∃ w : WeightedSupport n, redPattern w = (redList d.positioned).val ∧
      weightAt w = blueMultiplicity d.positioned := by
  obtain ⟨ordered,planar,joined⟩ := diagram_support_admissible d
  obtain ⟨k,s,ho,hr⟩ := shape_of_admissible _ _ (redList_toroidal d) ordered planar joined
  exact ⟨weightFromShape _ s ho,(weightFromShape_red _ s ho).trans hr,weightFromShape_counts _ s ho⟩

noncomputable def toWeight (n : ℕ) (d : RedDiagrams n) : WeightedSupport n :=
  Classical.choose (diagram_weight_exists d)

theorem toWeight_red {n : ℕ} (d : RedDiagrams n) :
    redPattern (toWeight n d) = (redList d.positioned).val :=
  (Classical.choose_spec (diagram_weight_exists d)).1

theorem toWeight_counts {n : ℕ} (d : RedDiagrams n) :
    weightAt (toWeight n d) = blueMultiplicity d.positioned :=
  (Classical.choose_spec (diagram_weight_exists d)).2

/-- No two canonically numbered red-rooted map diagrams yield the same
weighted six-gap support. This gives the original counting upper bound. -/
theorem toWeight_injective (n : ℕ) : Function.Injective (toWeight n) := by
  intro d e he
  obtain ⟨dp,dc⟩ := diagram_geometry d
  obtain ⟨ep,ec⟩ := diagram_geometry e
  have sd : Separate d.positioned := fun _ h => distinct_blue_gaps d.positioned dp dc h
  have se : Separate e.positioned := fun _ h => distinct_blue_gaps e.positioned ep ec h
  have red := (toWeight_red d).symm.trans ((congrArg redPattern he).trans (toWeight_red e))
  have counts := (toWeight_counts d).symm.trans ((congrArg weightAt he).trans (toWeight_counts e))
  have mates : redMate d.positioned = redMate e.positioned := by
    funext i
    exact (redList_mate _ i).symm.trans ((congrArg (fun r => pairMate r i) red).trans (redList_mate _ i))
  exact Subtype.ext (pairing_rigid d.positioned e.positioned sd se dp ep mates counts)


end OMA.S_oeis_a006415.ChordProof

-- Irvine.lean
namespace OMA.S_oeis_a006415

/-- Sean A. Irvine's formula for every n, using the independent count
of valid rooted toroidal maps with a distinguished spanning tree. -/
theorem irvine_conjecture : IrvineConjecture :=
  irvine_of_diagram_embeddings
    (fun n => ⟨ChordProof.toWeight n, ChordProof.toWeight_injective n⟩)
    (fun n => ⟨SixSlots.expandedDiagram, SixSlots.expandedDiagram_injective n⟩)

/-- The same conclusion with both sides expanded to the public parameters. -/
theorem mapCount_formula (n : ℕ) :
    mapCount n =
      4 * (n + 4).choose 4 + 84 * (n + 4).choose 5 +
      456 * (n + 4).choose 6 + 996 * (n + 4).choose 7 +
      950 * (n + 4).choose 8 + 330 * (n + 4).choose 9 :=
  irvine_conjecture n

end OMA.S_oeis_a006415

theorem OMA.solution : type_of% @OMA.S_oeis_a006415.main :=
  OMA.S_oeis_a006415.irvine_conjecture
