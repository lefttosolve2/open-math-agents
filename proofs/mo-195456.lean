import OMAStatements.S_mo_195456
import Mathlib

open OMA.S_mo_195456

private theorem root_list_mem {G R : Type*} [Group G] (H : Subgroup G) (f : R → G)
    (l : List R) (h : ∀ r ∈ l, f r ∈ H) : (l.map f).prod ∈ H := by
  induction l with
  | nil => exact H.one_mem
  | cons r l ih => exact H.mul_mem (h r (by simp)) (ih (fun i hi => h i (by simp [hi])))

private theorem conj_word_mem {G R : Type*} [Group G] (Q : Subgroup G) (w : G)
    (f : R → G) (l : List R) (h : ∀ r ∈ l, w⁻¹ * f r * w ∈ Q) :
    w⁻¹ * (l.map f).prod * w ∈ Q := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hh := Q.mul_mem (h r (by simp)) (ih (fun i hi => h i (by simp [hi])))
    convert hh using 1 <;> simp <;> group

private theorem coords_cell {G R : Type*} [Group G] (u : RootMaps G R)
    (B T Q : Subgroup G) (w : G) (c : Chart u B T w) (p L : R → Bool)
    (hT : T ≤ Q) (hQ : ∀ r, (u r).range ≤ Q ↔ (p r || L r) = true) :
    cell B Q w = {x | ∃ z, (QuotientGroup.mk (word u (surviving c p L) z * w) : G ⧸ Q) = x} := by
  let keep := fun r => !(p (c.invAct r) || L (c.invAct r))
  let s := c.roots.filter fun r => !keep r
  let a := surviving c p L
  have perm : (a ++ s).Perm c.roots := List.filter_append_perm keep c.roots
  ext x
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨z,d,hd,hb'⟩ := c.factor _ perm b hb
    have split : b = word u a z * word u s z * d := by simpa [word] using hb'
    have hs : w⁻¹ * word u s z * w ∈ Q := by
      apply conj_word_mem
      intro r hr
      have hr' := (List.mem_filter.mp hr).2
      apply (hQ _).2 _ (c.transport r _)
      simpa [keep] using hr'
    refine ⟨z, QuotientGroup.eq.mpr ?_⟩
    rw [split]
    have h := Q.mul_mem hs (hT (c.torus d hd))
    change (word u a z * w)⁻¹ * (word u a z * word u s z * d * w) ∈ Q
    convert h using 1 <;> group
  · rintro ⟨z,rfl⟩
    refine ⟨_, ?_, rfl⟩
    apply root_list_mem
    intro r hr
    exact c.inside r (List.mem_filter.mp hr).1 ⟨_, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_195456.main := by
  intro G R ι _ _ _ u B Bminus T Q w v c e p L ρ block _ hT hQ flag
  dsimp only
  have hc := coords_cell u B T Q w c p L hT hQ
  have he := coords_cell u Bminus T Q v e p L hT hQ
  refine ⟨hc, ?_⟩
  rw [hc, he]
  have eqn (a b : G) : ((QuotientGroup.mk b : G ⧸ Q) = QuotientGroup.mk a) ↔
      ∀ i j, block j < block i → (∑ k, ((ρ b)⁻¹).val i k * (ρ a).val k j) = 0 := by
    rw [QuotientGroup.eq, flag, map_mul, map_inv]
    rfl
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,y,hy⟩
    exact ⟨z,y,rfl,(eqn _ _).1 hy⟩
  · rintro ⟨z,y,rfl,h⟩
    exact ⟨⟨z,rfl⟩,y,(eqn _ _).2 h⟩
