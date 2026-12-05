import OMAStatements.S_mo_374940
import Mathlib

/-!
Counterexample: the spaces `Set.Ici (k : ℕ∞)` with the inclusions as bonding maps (open maps, since
each `Set.Ici k` is open in `ℕ∞`). The inverse limit is the single point `⊤`, whose image in the
stage `0` is `{⊤}`, which is not open since `⊤` is a limit of natural numbers.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374940.main) := by
  intro h
  have hcomp : ∀ k : ℕ, CompactSpace ↥(Set.Ici ((k : ℕ) : ℕ∞)) :=
    fun k => isCompact_iff_compactSpace.mp isClosed_Ici.isCompact
  have hopenIci : ∀ k : ℕ, IsOpen (Set.Ici ((k : ℕ) : ℕ∞)) := by
    intro k
    cases k with
    | zero => simp
    | succ n =>
      have : Set.Ici ((n + 1 : ℕ) : ℕ∞) = Set.Ioi (n : ℕ∞) := by
        ext x
        simp only [Set.mem_Ici, Set.mem_Ioi, Nat.cast_add, Nat.cast_one]
        exact ENat.add_one_le_iff (ENat.natCast_ne_top n)
      rw [this]
      exact isOpen_Ioi
  have hopenMap : ∀ i j : ℕ, ∀ hij : i ≤ j, IsOpenMap (Set.inclusion
      (Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hij) : Set.Ici (j : ℕ∞) ⊆ Set.Ici (i : ℕ∞))) :=
    fun i j hij => (hopenIci j).isOpenMap_inclusion _
  have hnottop : ∀ s : Set ℕ∞, IsOpen s → ⊤ ∈ s → ∃ n : ℕ, ((n : ℕ) : ℕ∞) ∈ s := by
    intro s hs htop
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hs.mem_nhds htop) ⟨0, by simp⟩
    lift l to ℕ using hl.ne
    exact ⟨l + 1, hsub ⟨by exact_mod_cast Nat.lt_succ_self l, le_top⟩⟩
  have key := h ℕ (fun k => ↥(Set.Ici ((k : ℕ) : ℕ∞)))
    (fun {i j} hij => Set.inclusion (Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hij)))
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => continuous_inclusion _)
    (fun i j hij => hopenMap i j hij)
    (fun _ => (CategoryTheory.Functor.const _).obj (AddCommGrpCat.of PUnit))
    (fun _ _ _ _ => rfl) ⊤ 0
  let φ : ℕ∞ → ↥(Set.Ici (((0 : ℕ) : ℕ) : ℕ∞)) := fun y => ⟨y, by simp⟩
  have hφ : Continuous φ := continuous_id.subtype_mk _
  obtain ⟨n, hn⟩ := hnottop _ (key.preimage hφ)
    ⟨⟨fun _ => ⟨⊤, Set.mem_Ici.mpr le_top⟩, fun _ _ _ => rfl⟩, trivial, rfl⟩
  obtain ⟨x, -, hx⟩ := hn
  have h1 := congrArg Subtype.val (x.2 0 (n + 1) (Nat.zero_le _))
  have h2 := congrArg Subtype.val hx
  have h3 := (x.val (n + 1)).2
  simp only [Set.mem_Ici] at h3
  have h4 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := h3.trans (le_of_eq (h1.trans h2))
  exact absurd (Nat.cast_le.mp h4) (by omega)
