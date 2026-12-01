import OMAStatements.S_mo_66473
import Mathlib

open OMA.S_mo_66473

theorem OMA.solution : type_of% @OMA.S_mo_66473.main := by
  intro G A _ _ _ _ _ _ _ _
  classical
  let D := d1 G A
  let R := row G A
  have mem (c z : C2 G A) : z ∈ R c ↔ ∃ b, c + D b = z := by
    simp [R, row, D]
  have selfmem (c : C2 G A) : c ∈ R c := (mem _ _).2 ⟨0, by simp⟩
  have incl {c d : C2 G A} (h : c ∈ R d) : R c ⊆ R d := by
    obtain ⟨b, rfl⟩ := (mem _ _).1 h
    intro z hz
    obtain ⟨t, rfl⟩ := (mem _ _).1 hz
    exact (mem _ _).2 ⟨b+t, by rw [map_add, add_assoc]⟩
  let q := QuotientAddGroup.mk' (cob G A).range
  have crit (x y : (d2 G A).ker) : x.val ∈ R y.val ↔ q x = q y := by
    rw [mem]
    change (∃ b, y.val + D b = x.val) ↔ (QuotientAddGroup.mk x : H2 G A) = QuotientAddGroup.mk y
    rw [QuotientAddGroup.eq_iff_sub_mem]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, Subtype.ext ?_⟩
      change D b = x.val - y.val
      rw [← hb]; abel
    · rintro ⟨b, hb⟩
      have he : D b = x.val - y.val := congrArg Subtype.val hb
      exact ⟨b, by rw [he]; abel⟩
  have same (x y : (d2 G A).ker) (h : q x = q y) : R x.val = R y.val :=
    Finset.Subset.antisymm (incl ((crit _ _).2 h)) (incl ((crit _ _).2 h.symm))
  have qs : Function.Surjective q := QuotientAddGroup.mk_surjective
  let rep := Function.surjInv qs
  have spec (x : H2 G A) : q (rep x) = x := Function.rightInverse_surjInv qs x
  let f (x : H2 G A) : ↥(rows G A) := ⟨R (rep x).val, by
    apply Finset.mem_image.mpr
    exact ⟨(rep x).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rep x).property⟩, rfl⟩⟩
  have formula (x : (d2 G A).ker) : (f (q x)).val = R x.val := same _ _ (spec _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      have he : R (rep x).val = R (rep y).val := congrArg Subtype.val h
      have hm := selfmem (rep x).val
      rw [he] at hm
      simpa only [spec] using (crit _ _).1 hm
    · rintro ⟨s, hs⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      let z : (d2 G A).ker := ⟨c, (Finset.mem_filter.mp hc).2⟩
      exact ⟨q z, Subtype.ext (formula z)⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro x y
  obtain ⟨u, rfl⟩ := qs x
  obtain ⟨v, rfl⟩ := qs y
  change (f (q u + q v)).val = addRows G A (f (q u)).val (f (q v)).val
  rw [← map_add, formula, formula, formula]
  change R (u.val + v.val) = (R u.val).biUnion (fun c => (R v.val).image (fun d => c + d))
  ext z
  rw [mem, Finset.mem_biUnion]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨u.val, selfmem _, Finset.mem_image.mpr ⟨v.val + D b, (mem _ _).2 ⟨b, rfl⟩, by abel⟩⟩
  · rintro ⟨c, hc, hz⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, rfl⟩ := (mem _ _).1 hc
    obtain ⟨b, rfl⟩ := (mem _ _).1 hd
    exact ⟨a+b, by rw [map_add]; abel⟩
