import OMAStatements.S_mo_145135
import Mathlib
open Set OMA.S_mo_145135
private theorem extractSet {α : Type*} {s : Set α} (hs : s.Infinite) : ∃ t ⊆ s, t.Countable ∧ t.Infinite := by
  let v := hs.natEmbedding
  exact ⟨range (fun n => (v n).val), range_subset_iff.mpr (fun n => (v n).property), countable_range _, infinite_range_of_injective (Subtype.val_injective.comp v.injective)⟩
theorem OMA.solution : type_of% @OMA.S_mo_145135.main := by
  intro e hi hc
  classical
  have bounded (s : Set X) (hs : s.Countable) : J s := by
    letI := hs.to_subtype
    let v (x : s) : Ordinal := Order.succ x.val.1.val
    have hv (x : s) : v x < Ordinal.omega 1 := by
      unfold v
      have h := x.val.1.property
      change x.val.1.val < Ordinal.omega 1 at h
      apply Order.IsSuccLimit.succ_lt _ h
      first | simpa only [← Cardinal.ord_aleph] using (Cardinal.isSuccLimit_ord (c := Cardinal.aleph 1) (by simp)) | rw [← Cardinal.ord_aleph]; apply Cardinal.isSuccLimit_ord; simp | rw [← Cardinal.ord_aleph]; exact Cardinal.isSuccLimit_ord _ (by simp)
    refine ⟨⟨⨆ x, v x, Ordinal.iSup_lt_omega_one hv⟩, ?_⟩
    intro p hp
    exact (Order.lt_succ p.1.val).trans_le (le_ciSup (Ordinal.bddAbove_of_small) (⟨p,hp⟩ : s))
  have small (s : Set X) (hs : J s) : s.Countable := by
    obtain ⟨a,ha⟩ := hs
    apply Function.Injective.countable (f := fun x : s => (e a x.val.1, x.val.2))
    intro x y h
    exact Subtype.ext (Prod.ext (hi a (ha x.property) (ha y.property) (congrArg Prod.fst h)) (congrArg (@Prod.snd ℕ ℕ) h))
  constructor
  · refine ⟨small, fun s hs => bounded s hs.countable, fun _ _ h ht => bounded _ ((small _ ht).mono h), fun _ _ hs ht => bounded _ ((small _ hs).union (small _ ht)), ?_⟩
    intro u hu
    refine ⟨_, bounded _ (countable_iUnion fun n => small _ (hu n)), fun n => ?_⟩
    rw [Set.diff_eq_empty.mpr (subset_iUnion u n)]
    exact finite_empty
  let topA (s : Set X) (h : J s) := Classical.choose h
  let f (s : Set X) (p : X) : Fin 2 := if h : J s then if e (topA s h) p.1 = p.2 then 1 else 0 else 0
  have coh (a b : W) : {p : X | p.1 < a ∧ p.1 < b ∧ (e a p.1 = p.2) ≠ (e b p.1 = p.2)}.Finite := by
    wlog h : a ≤ b generalizing a b
    · exact (this b a (le_of_not_ge h)).subset fun p hp => ⟨hp.2.1,hp.1,Ne.symm hp.2.2⟩
    let bad := {i : W | i < a ∧ e a i ≠ e b i}
    have hb : bad.Finite := hc a b h
    apply ((hb.image (fun i => (i,e a i))).union (hb.image (fun i => (i,e b i)))).subset
    rintro ⟨i,n⟩ ⟨ha,_,hn⟩
    change (e a i = n) ≠ (e b i = n) at hn
    have H : i ∈ bad := ⟨ha, fun h' => hn (by rw [h'])⟩
    by_cases h' : e a i = n
    · exact Or.inl ⟨i,H,Prod.ext rfl h'⟩
    · have h'' : e b i = n := by by_contra hh; simp [h',hh] at hn
      exact Or.inr ⟨i,H,Prod.ext rfl h''⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s t hs ht
    apply (coh (topA s hs) (topA t ht)).subset
    rintro p ⟨⟨hps,hpt⟩,hne⟩
    exact ⟨hs.choose_spec hps,ht.choose_spec hpt,fun hh => hne (by simp [f,hs,ht,hh])⟩
  · rintro ⟨d,hd,H⟩
    obtain ⟨s,hsd,hcs,his⟩ := (extractSet (fun h => hd h.countable : d.Infinite))
    apply his
    apply (Set.finite_iUnion fun k : Fin 2 => H s (bounded s hcs) k).subset
    intro p hp
    exact mem_iUnion.mpr ⟨f s p, ⟨⟨hsd hp,hp⟩,rfl⟩⟩
  · rintro ⟨g,hg⟩
    let row (i : W) : ℕ := if h : ∃ n, g (i,n) = 1 then h.choose else 0
    have loc (a : W) : {i | i < a ∧ row i ≠ e a i}.Finite := by
      have hD : J (D a) := ⟨a,Subset.rfl⟩
      let b := topA (D a) hD
      have H := ((hg (D a) hD).union (coh a b)).image Prod.fst
      apply H.subset
      rintro i ⟨hi',hn⟩
      have hib : i < b := hD.choose_spec (show (i,0) ∈ D a from hi')
      by_cases ex : ∃ n, g (i,n) = 1
      · refine ⟨(i,row i), ?_, rfl⟩
        have hr : g (i,row i) = 1 := by simpa [row,ex] using ex.choose_spec
        by_cases hbr : e b i = row i
        · exact Or.inr ⟨hi',hib,fun hh => hn ((Eq.mp hh.symm hbr).symm)⟩
        · exact Or.inl ⟨hi',by change e (topA (D a) hD) i ≠ row i at hbr; simp [f,hD,hbr,hr]⟩
      · refine ⟨(i,e b i), Or.inl ⟨hi',?_⟩,rfl⟩
        simpa [f,hD,b] using (fun h => ex ⟨e b i,h⟩ : g (i,e b i) ≠ 1)
    have fib (n : ℕ) : {i | row i = n}.Finite := by
      by_contra inf
      obtain ⟨s,hs,hcs,his⟩ := extractSet inf
      obtain ⟨a,ha⟩ := bounded _ (hcs.image (fun i => (i,0)))
      have hlt (i) (h : i ∈ s) : i < a := ha ⟨i,h,rfl⟩
      apply his
      have hsing : ({i | i < a ∧ e a i = n} : Set W).Subsingleton := fun x hx y hy => hi a hx.1 hy.1 (hx.2.trans hy.2.symm)
      apply ((loc a).union hsing.finite).subset
      intro i h
      by_cases hh : row i = e a i
      · exact Or.inr ⟨hlt i h,hh ▸ hs h⟩
      · exact Or.inl ⟨hlt i h,hh⟩
    have cnt : Countable W := by
      apply Set.countable_univ_iff.mp
      apply (countable_iUnion fun n => (fib n).countable).mono
      exact fun i _ => mem_iUnion.mpr ⟨row i,rfl⟩
    have hh := Cardinal.mk_le_aleph0 (α := W)
    rw [Ordinal.mk_Iio_ordinal,Ordinal.card_omega] at hh
    simpa using hh
