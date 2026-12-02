import OMAStatements.S_mo_499696
import Mathlib

open Set Filter Topology
open OMA.S_mo_499696

namespace Mo499696Proof

private abbrev I01 : Type := Set.Icc (0 : ℝ) 1

private def openC : Set I01 :=
  {x | 0 < (x : ℝ) ∧ (x : ℝ) < 1}

private lemma isOpen_openC : IsOpen openC :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

private lemma tendsto_one_div_add_two :
    Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have h : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
      (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k : ℕ => k + 1) := by
    funext k
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  rw [h]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

private lemma not_globallyConstructible_openC : ¬ GloballyConstructible openC := by
  rintro ⟨n, U, V, hU, hV, hC⟩
  have hcomp : IsCompact openC := by
    rw [hC]
    refine isCompact_iUnion fun i => ?_
    have hUi : IsCompact (U i) := by
      have h := (hU i).2 Set.univ isOpen_univ isCompact_univ
      simpa [Set.inter_univ] using h
    have hVi : IsClosed (Set.univ \ V i) := by
      rw [← Set.compl_eq_univ_sdiff]
      exact (hV i).1.isClosed_compl
    exact hUi.inter_right hVi
  have hclosed : IsClosed openC := hcomp.isClosed
  let seq : ℕ → I01 := fun k =>
    ⟨1 / ((k : ℝ) + 2), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hmem : ∀ k, seq k ∈ openC := by
    intro k
    refine ⟨by positivity, ?_⟩
    change 1 / ((k : ℝ) + 2) < 1
    rw [div_lt_one (by positivity)]
    linarith
  let zeroPt : I01 := ⟨0, by norm_num, by norm_num⟩
  have htend : Tendsto seq atTop (𝓝 zeroPt) := by
    rw [tendsto_subtype_rng]
    exact tendsto_one_div_add_two
  have h0 : zeroPt ∈ openC := hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  exact lt_irrefl (0 : ℝ) h0.1

private lemma retroCompact_of_connected_noncompact {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [ConnectedSpace Y] (hnc : ¬ CompactSpace Y) (A : Set Y) :
    RetroCompact A := by
  intro K hK_open hK_comp
  have hK_clopen : IsClopen K := ⟨hK_comp.isClosed, hK_open⟩
  rcases isClopen_iff.mp hK_clopen with rfl | rfl
  · simp
  · exact (hnc ⟨hK_comp⟩).elim

private lemma globallyConstructible_of_open_retroCompact {Y : Type} [TopologicalSpace Y]
    {A : Set Y} (hopen : IsOpen A) (hrc : RetroCompact A) : GloballyConstructible A := by
  refine ⟨1, fun _ => A, fun _ => ∅, fun _ => ⟨hopen, hrc⟩,
    fun _ => ⟨isOpen_empty, fun U _ _ => by simp⟩, ?_⟩
  ext y
  simp

private lemma constructible_openC : Constructible openC := by
  intro x
  by_cases hx : (x : ℝ) < 1
  · let U : Set I01 := {y | (y : ℝ) < 1}
    have hU_open : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
    refine ⟨U, hU_open, hx, ?_⟩
    have hconn_ico : ConnectedSpace (Set.Ico (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ico (by norm_num))
    let g : Set.Ico (0 : ℝ) 1 → U := fun t => ⟨⟨t.1, t.2.1, t.2.2.le⟩, t.2.2⟩
    have hg_cont : Continuous g :=
      (continuous_subtype_val.subtype_mk _).subtype_mk _
    have hg_surj : Function.Surjective g := by
      rintro ⟨⟨y, hy0, _⟩, hy1⟩
      exact ⟨⟨y, hy0, hy1⟩, rfl⟩
    have hU_conn : ConnectedSpace U := by
      have huniv : IsConnected (Set.univ : Set U) := hg_surj.range_eq ▸ isConnected_range hg_cont
      exact { isPreconnected_univ := huniv.isPreconnected, toNonempty := ⟨⟨x, hx⟩⟩ }
    have hU_nc : ¬ CompactSpace U := by
      intro hcomp
      have hico_comp : IsCompact (Set.Ico (0 : ℝ) 1) := by
        have himg : (fun u : U => (u.1 : ℝ)) '' Set.univ = Set.Ico (0 : ℝ) 1 := by
          ext r
          simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ico]
          constructor
          · rintro ⟨⟨⟨y, hy0, _⟩, hy1⟩, rfl⟩; exact ⟨hy0, hy1⟩
          · rintro ⟨hr0, hr1⟩; exact ⟨⟨⟨r, hr0, hr1.le⟩, hr1⟩, rfl⟩
        rw [← himg]
        exact isCompact_univ.image (continuous_subtype_val.comp continuous_subtype_val)
      have hclosed : IsClosed (Set.Ico (0 : ℝ) 1) := hico_comp.isClosed
      let seq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
      have hmem : ∀ k, seq k ∈ Set.Ico (0 : ℝ) 1 := by
        intro k
        have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
        have hle : 1 / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have htend : Tendsto seq atTop (𝓝 (1 : ℝ)) := by
        simpa [seq] using tendsto_const_nhds.sub tendsto_one_div_add_two
      have h1 : (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
      exact lt_irrefl (1 : ℝ) h1.2
    have hA_open : IsOpen ((Subtype.val : U → I01) ⁻¹' openC) :=
      isOpen_openC.preimage continuous_subtype_val
    exact globallyConstructible_of_open_retroCompact hA_open
      (retroCompact_of_connected_noncompact hU_nc _)
  · push Not at hx
    have hx_pos : 0 < (x : ℝ) := by linarith
    let U : Set I01 := {y | 0 < (y : ℝ)}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
    refine ⟨U, hU_open, hx_pos, ?_⟩
    have hconn_ioc : ConnectedSpace (Set.Ioc (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioc (by norm_num))
    let g : Set.Ioc (0 : ℝ) 1 → U := fun t => ⟨⟨t.1, t.2.1.le, t.2.2⟩, t.2.1⟩
    have hg_cont : Continuous g :=
      (continuous_subtype_val.subtype_mk _).subtype_mk _
    have hg_surj : Function.Surjective g := by
      rintro ⟨⟨y, _, hy1⟩, hy0⟩
      exact ⟨⟨y, hy0, hy1⟩, rfl⟩
    have hU_conn : ConnectedSpace U := by
      have huniv : IsConnected (Set.univ : Set U) := hg_surj.range_eq ▸ isConnected_range hg_cont
      exact { isPreconnected_univ := huniv.isPreconnected, toNonempty := ⟨⟨x, hx_pos⟩⟩ }
    have hU_nc : ¬ CompactSpace U := by
      intro hcomp
      have hioc_comp : IsCompact (Set.Ioc (0 : ℝ) 1) := by
        have himg : (fun u : U => (u.1 : ℝ)) '' Set.univ = Set.Ioc (0 : ℝ) 1 := by
          ext r
          simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioc]
          constructor
          · rintro ⟨⟨⟨y, _, hy1⟩, hy0⟩, rfl⟩; exact ⟨hy0, hy1⟩
          · rintro ⟨hr0, hr1⟩; exact ⟨⟨⟨r, hr0.le, hr1⟩, hr0⟩, rfl⟩
        rw [← himg]
        exact isCompact_univ.image (continuous_subtype_val.comp continuous_subtype_val)
      have hclosed : IsClosed (Set.Ioc (0 : ℝ) 1) := hioc_comp.isClosed
      let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
      have hmem : ∀ k, seq k ∈ Set.Ioc (0 : ℝ) 1 := by
        intro k
        have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
        have hle : 1 / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact ⟨hpos, hle⟩
      have htend : Tendsto seq atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_two
      have h0 : (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
      exact lt_irrefl (0 : ℝ) h0.1
    have hA_open : IsOpen ((Subtype.val : U → I01) ⁻¹' openC) :=
      isOpen_openC.preimage continuous_subtype_val
    exact globallyConstructible_of_open_retroCompact hA_open
      (retroCompact_of_connected_noncompact hU_nc _)

end Mo499696Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro hmain
  have hcomp : CompactSpace Mo499696Proof.I01 :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hiff := hmain Mo499696Proof.I01 hcomp Mo499696Proof.openC
  exact Mo499696Proof.not_globallyConstructible_openC
    (hiff.mp Mo499696Proof.constructible_openC)
