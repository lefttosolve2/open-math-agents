import OMAStatements.S_mo_319920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319920.main := by
  intro h
  have hpre : @PreconnectedSpace (ℕ → ℝ) OMA.S_mo_319920.boxTopology :=
    (@PathConnectedSpace.connectedSpace _ OMA.S_mo_319920.boxTopology h).toPreconnectedSpace
  let B : Set (ℕ → ℝ) := {f | ∃ M : ℝ, ∀ i, |f i| ≤ M}
  have hU : ∀ f : ℕ → ℝ, @IsOpen _ OMA.S_mo_319920.boxTopology
      (Set.pi Set.univ (fun i => Set.Ioo (f i - 1) (f i + 1))) := by
    intro f
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨_, fun i => isOpen_Ioo, rfl⟩
  have hmem : ∀ f : ℕ → ℝ, f ∈ Set.pi Set.univ (fun i => Set.Ioo (f i - 1) (f i + 1)) := by
    intro f i _
    exact ⟨by linarith, by linarith⟩
  have hopen : @IsOpen _ OMA.S_mo_319920.boxTopology B := by
    rw [@isOpen_iff_forall_mem_open _ OMA.S_mo_319920.boxTopology]
    intro f hf
    refine ⟨_, ?_, hU f, hmem f⟩
    intro g hg
    obtain ⟨M, hM⟩ := hf
    refine ⟨M + 1, fun i => ?_⟩
    have h2 := hg i (Set.mem_univ i)
    have h1 := hM i
    rw [abs_le] at h1 ⊢
    exact ⟨by linarith [h2.1, h2.2], by linarith [h2.1, h2.2]⟩
  have hcompl : @IsOpen _ OMA.S_mo_319920.boxTopology Bᶜ := by
    rw [@isOpen_iff_forall_mem_open _ OMA.S_mo_319920.boxTopology]
    intro f hf
    refine ⟨_, ?_, hU f, hmem f⟩
    intro g hg hgB
    apply hf
    obtain ⟨M, hM⟩ := hgB
    refine ⟨M + 1, fun i => ?_⟩
    have h2 := hg i (Set.mem_univ i)
    have h1 := hM i
    rw [abs_le] at h1 ⊢
    exact ⟨by linarith [h2.1, h2.2], by linarith [h2.1, h2.2]⟩
  have hclopen : @IsClopen _ OMA.S_mo_319920.boxTopology B :=
    ⟨@IsClosed.mk _ OMA.S_mo_319920.boxTopology _ hcompl, hopen⟩
  rcases (@isClopen_iff _ OMA.S_mo_319920.boxTopology hpre B).1 hclopen with h0 | h1
  · have hz : (fun _ : ℕ => (0 : ℝ)) ∈ B := ⟨0, fun i => by simp⟩
    rw [h0] at hz
    exact hz
  · have hid : (fun i : ℕ => (i : ℝ)) ∈ B := by
      rw [h1]
      trivial
    obtain ⟨M, hM⟩ := hid
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have h3 : |(n : ℝ)| ≤ M := hM n
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at h3
    linarith
