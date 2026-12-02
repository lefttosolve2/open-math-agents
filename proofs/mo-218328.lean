import OMAStatements.S_mo_218328
import Mathlib
open OMA.S_mo_218328
private def supp (S : ℤ → Prop) (i : ℤ) : AddSubgroup ℤ where
  carrier := {x | i ∉ {j | S j} → x = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb hn; simp [ha hn, hb hn]
  neg_mem' := by intro a ha hn; simp [ha hn]
private def transfer {S T : ℤ → Prop} {i j : ℤ} (p : Prop) [Decidable p] (hp : p → S i → T j) : supp S i →+ supp T j where
  toFun x := ⟨if p then x.val else 0, by
    by_cases h : p
    · simp only [if_pos h]
      intro hn
      exact x.property (fun hi => hn (hp h hi))
    · simp only [if_neg h]
      intro hn
      rfl⟩
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; by_cases h : p <;> simp [h]
private def obj (S : ℤ → Prop) (disk : Bool) (hd : disk = true → S (-1)) : Cpx where
  A i := AddCommGrpCat.of (supp S i)
  d i j := transfer (disk = true ∧ i = 0 ∧ j = -1) (by rintro ⟨h,_,rfl⟩ _; exact hd h)
  shape i j hn := by ext x; change (if _ then _ else _) = (0 : ℤ); simp [show ¬ (disk = true ∧ i = 0 ∧ j = -1) by omega]
  sq i j k x := by apply Subtype.ext; change (if _ then (if _ then _ else _) else _) = (0 : ℤ); split <;> simp_all
private abbrev D := obj (fun i => i = 0 ∨ i = -1) true (by simp)
private abbrev O := obj (fun i => i = 0) false (by simp)
private abbrev Z := obj (fun _ => False) false (by simp)
private def proj : Map D O where
  f i := transfer (i = 0) (fun h _ => h)
  comm i j x := by
    apply Subtype.ext
    change (if j = 0 then (if true = true ∧ i = 0 ∧ j = -1 then x.val else 0) else 0) = (0 : ℤ)
    by_cases hj : j = 0 <;> simp [hj]
private def nul (C E : Cpx) : Map C E where
  f _ := 0
  comm := by simp
private theorem zval (i) (x : Z.A i) : x = 0 := by apply Subtype.ext; exact x.property (by simp)
theorem OMA.solution : type_of% @OMA.S_mo_218328.main := by
  refine ⟨D,O,Z,proj,nul D Z, ⟨nul Z D, ?_, ?_⟩, ?_⟩
  · refine ⟨fun i j => transfer (i = -1 ∧ j = 0) (by rintro ⟨_,rfl⟩ _; exact Or.inl rfl), ?_⟩
    intro i x
    apply Subtype.ext
    change x.val - 0 = (if _ then (if _ then _ else _) else _) + (if _ then (if _ then _ else _) else _)
    by_cases h : i = 0
    · subst i; norm_num
    by_cases k : i = -1
    · subst i; norm_num
    · simp [h,k,x.property (show ¬ (i = 0 ∨ i = -1) from not_or_intro h k)]
  · refine ⟨fun _ _ => 0, ?_⟩; intro i x; rw [zval i x]; simp [nul]
  · rintro ⟨H,P,s,a,b,e,nat,inv,hh,_⟩
    let x : D.A 0 := ⟨1, fun hn => False.elim (hn (Or.inl rfl))⟩
    have az : a.f 0 x = 0 := by
      obtain ⟨t⟩ := e 0
      apply t.injective
      rw [map_zero]; exact zval _ _
    have bz := nat 0 x
    rw [az,map_zero] at bz
    obtain ⟨h,eqn⟩ := hh
    have q := eqn 0 (proj.f 0 x)
    rw [bz,map_zero,sub_zero] at q
    have hz (i j : ℤ) (y : O.A i) : O.d i j y = 0 := by apply Subtype.ext; rfl
    simp only [hz,map_zero,add_zero] at q
    have := congrArg Subtype.val q
    change (1 : ℤ) = 0 at this
    norm_num at this
