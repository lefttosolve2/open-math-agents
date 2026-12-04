import OMAStatements.S_mo_357665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357665.main := by
  intro H _ _ κ hD ι _ _ hκ
  constructor
  · intro x
    refine ⟨{y : ι × H | y.1 = x.1}, ?_, rfl, ?_⟩
    · change IsOpen (Prod.fst ⁻¹' {x.1})
      exact (isOpen_discrete {x.1}).preimage continuous_fst
    · exact
        ⟨{ toFun := fun y => y.1.2
           invFun := fun y => ⟨((x.1, y) : ι × H), rfl⟩
           left_inv := by
             intro y
             apply Subtype.ext
             apply Prod.ext
             · exact y.2.symm
             · rfl
           right_inv := by
             intro y
             rfl
           continuous_toFun := continuous_snd.comp continuous_subtype_val
           continuous_invFun := by fun_prop }⟩
  · rintro ⟨U, hU, ⟨e⟩⟩
    obtain ⟨D, hDdense, hDcard⟩ := hD
    have hFiberOpen (i : ι) : IsOpen {p : ι × H | p.1 = i} := by
      change IsOpen (Prod.fst ⁻¹' {i})
      exact (isOpen_discrete {i}).preimage continuous_fst
    have hVne (i : ι) : (e '' {p : ι × H | p.1 = i}).Nonempty := by
      refine ⟨e (i, Classical.arbitrary H), ?_⟩
      exact ⟨(i, Classical.arbitrary H), rfl, rfl⟩
    have hDi (i : ι) :
        ∃ d : H, d ∈ D ∧ d ∈ Subtype.val '' (e '' {p : ι × H | p.1 = i}) := by
      have hopen : IsOpen (Subtype.val '' (e '' {p : ι × H | p.1 = i})) :=
        hU.isOpenMap_subtype_val _ (e.isOpenMap _ (hFiberOpen i))
      have hne : (Subtype.val '' (e '' {p : ι × H | p.1 = i})).Nonempty :=
        (hVne i).image Subtype.val
      obtain ⟨d, hdD, hdV⟩ := hDdense.inter_open_nonempty _ hopen hne
      exact ⟨d, hdV, hdD⟩
    choose d hdD hdV using hDi
    have hf : Function.Injective (fun i : ι => (⟨d i, hdD i⟩ : D)) := by
      intro i j hij
      have hdij : d i = d j := congrArg (fun x : D => x.1) hij
      obtain ⟨vi, hvi, hvdi⟩ := hdV i
      obtain ⟨pi, hpi, hpei⟩ := hvi
      obtain ⟨vj, hvj, hvdj⟩ := hdV j
      obtain ⟨pj, hpj, hpej⟩ := hvj
      have hvij : vi = vj := by
        apply Subtype.ext
        exact hvdi.trans (hdij.trans hvdj.symm)
      have hpij : pi = pj := by
        apply e.injective
        exact hpei.trans (hvij.trans hpej.symm)
      calc
        i = pi.1 := hpi.symm
        _ = pj.1 := congrArg Prod.fst hpij
        _ = j := hpj
    exact (not_le_of_gt hκ) ((Cardinal.mk_le_of_injective hf).trans_eq hDcard)
