import OMAStatements.S_arxiv_2012_02751
import Mathlib

open OMA.S_arxiv_2012_02751 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hpseudo A hA z ⟨hz_cl, hz_nA⟩
  by_contra hz_not
  have hU_open : IsOpen (closure (seqClosure A \ A))ᶜ := isClosed_closure.isOpen_compl
  have hz_U : z ∈ (closure (seqClosure A \ A))ᶜ := hz_not
  obtain ⟨W0, ⟨hW0_nhds, hW0_closed⟩, hW0_sub⟩ :=
    (closed_nhds_basis z).mem_iff.mp (hU_open.mem_nhds hz_U)
  obtain ⟨V, hVW0, hV_open, hz_V⟩ := mem_nhds_iff.mp hW0_nhds
  have hclV_sub : closure V ⊆ (closure (seqClosure A \ A))ᶜ :=
    (closure_minimal hVW0 hW0_closed).trans hW0_sub
  let B : Set X := A ∩ closure V
  have hz_clB : z ∈ closure B := by
    rw [mem_closure_iff]
    intro W hW hzW
    have hVW : IsOpen (V ∩ W) := hV_open.inter hW
    obtain ⟨y, ⟨hyV, hyW⟩, hyA⟩ := mem_closure_iff.mp hz_cl (V ∩ W) hVW ⟨hz_V, hzW⟩
    exact ⟨y, hyW, hyA, subset_closure hyV⟩
  have hB_not_closed : ¬ IsClosed B := by
    intro hBcl
    rw [hBcl.closure_eq] at hz_clB
    exact hz_nA hz_clB.1
  have hB_not_rad : ¬ RadiallyClosed B := fun hrad => hB_not_closed (hpseudo B hrad)
  unfold RadiallyClosed at hB_not_rad
  push Not at hB_not_rad
  rcases hB_not_rad with ⟨κ, _, hne, f, x, hfB, hftend, hx_nB⟩
  have hx_clV : x ∈ closure V :=
    isClosed_closure.mem_of_tendsto hftend (Eventually.of_forall fun i => (hfB i).2)
  have hx_nA : x ∉ A := fun hxA => hx_nB ⟨hxA, hx_clV⟩
  have hx_not_seq : x ∉ seqClosure A := by
    intro hxseq
    have hx_diff : x ∈ seqClosure A \ A := ⟨hxseq, hx_nA⟩
    have hx_cl : x ∈ closure (seqClosure A \ A) := subset_closure hx_diff
    exact hclV_sub hx_clV hx_cl
  have hA_ne : A.Nonempty := by
    obtain ⟨i0⟩ := hne
    exact ⟨f i0, (hfB i0).1⟩
  obtain ⟨e, he_surj⟩ := hA.exists_eq_range hA_ne
  have havoid : ∀ a ∈ A, ∃ i : κ.ord.ToType, ∀ j, i ≤ j → f j ≠ a := by
    intro a ha
    have hxa : x ≠ a := fun h => hx_nA (h ▸ ha)
    have hnhds : ({a}ᶜ : Set X) ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hxa
    have hev := hftend.eventually hnhds
    exact Filter.eventually_atTop.mp hev
  choose idx hidx using fun n : ℕ => havoid (e n) (by rw [he_surj]; exact ⟨n, rfl⟩)
  let v : ℕ → κ.ord.ToType := Nat.rec (idx 0) (fun n vn => max vn (idx (n + 1)))
  have hv_ge : ∀ n : ℕ, idx n ≤ v n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hv_mono : Monotone v := monotone_nat_of_le_succ fun n => le_max_left _ _
  have hv_top : Tendsto v atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro j
    have hfjA : f j ∈ A := (hfB j).1
    rw [he_surj] at hfjA
    rcases hfjA with ⟨n, hn⟩
    refine ⟨n, fun m hm => ?_⟩
    have hnotle : ¬ idx n ≤ j := fun hle => hidx n j hle hn.symm
    have hlt : j < idx n := lt_of_not_ge hnotle
    exact le_trans hlt.le (le_trans (hv_ge n) (hv_mono hm))
  have hfvtend : Tendsto (f ∘ v) atTop (𝓝 x) := hftend.comp hv_top
  exact hx_not_seq ⟨f ∘ v, fun n => (hfB (v n)).1, hfvtend⟩
