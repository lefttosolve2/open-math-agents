import OMAStatements.S_mo_442871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442871.main := by
  classical
  let seg (x : ℕ → Fin 3) (i : ℕ) : List (Fin 3) :=
    List.ofFn (fun k : Fin (i + 1) => x (i + k.1))
  let extend {N : ℕ} (x : Fin N → Fin 3) : ℕ → Fin 3 :=
    fun n => if hn : n < N then x ⟨n, hn⟩ else 0
  let res (N : ℕ) (x : ℕ → Fin 3) : Fin N → Fin 3 :=
    fun n => x n.1
  let Bad (N : ℕ) (x : ℕ → Fin 3) : Prop :=
    ∀ i j : ℕ, 0 < i → i < j → 2 * j < N → ¬(seg x i).Sublist (seg x j)
  let Q (N : ℕ) : Set (Fin N → Fin 3) := {x | Bad N (extend x)}
  let T (N : ℕ) : Set (ℕ → Fin 3) := {x | Bad N x}
  have seg_ext {N : ℕ} (x : Fin N → Fin 3) {i : ℕ} (hi : 2 * i < N) :
      seg (extend x) i = OMA.S_mo_442871.block x i hi := by
    unfold seg OMA.S_mo_442871.block
    apply congrArg (fun f : Fin (i + 1) → Fin 3 => List.ofFn f)
    funext k
    have hk : k.1 < i + 1 := k.isLt
    have hik : i + k.1 < N := by omega
    simp [extend, hik]
  have bad_congr {N : ℕ} {x y : ℕ → Fin 3}
      (hxy : ∀ k, k < N → x k = y k) : Bad N x ↔ Bad N y := by
    have hs {i : ℕ} (hi : 2 * i < N) : seg x i = seg y i := by
      unfold seg
      apply congrArg (fun f : Fin (i + 1) → Fin 3 => List.ofFn f)
      funext k
      apply hxy
      have hk : k.1 < i + 1 := k.isLt
      omega
    constructor
    · intro h i j hi0 hij hj hsub
      have hi : 2 * i < N := by omega
      apply h i j hi0 hij hj
      rw [hs hi, hs hj]
      exact hsub
    · intro h i j hi0 hij hj hsub
      have hi : 2 * i < N := by omega
      apply h i j hi0 hij hj
      rw [← hs hi, ← hs hj]
      exact hsub
  have T_eq (N : ℕ) : T N = res N ⁻¹' Q N := by
    ext x
    change Bad N x ↔ Bad N (extend (res N x))
    apply bad_congr
    intro k hk
    simp [extend, res, hk]
  have hres (N : ℕ) : Continuous (res N) := by
    change Continuous (fun (x : ℕ → Fin 3) (k : Fin N) => x k.1)
    exact continuous_pi (fun k => continuous_apply k.1)
  have hclosed (N : ℕ) : IsClosed (T N) := by
    rw [T_eq N]
    exact (isClosed_discrete (Q N)).preimage (hres N)
  have higman (x : ℕ → Fin 3) :
      ∃ i j : ℕ, 0 < i ∧ i < j ∧ (seg x i).Sublist (seg x j) := by
    have hfin : (Set.univ : Set (Fin 3)).PartiallyWellOrderedOn (· = ·) :=
      Set.finite_univ.partiallyWellOrderedOn
    have hH := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (· = ·) hfin
    obtain ⟨i, j, hij, hsub⟩ :=
      hH.exists_lt (f := fun n => seg x (n + 1)) (fun n y _ => Set.mem_univ y)
    refine ⟨i + 1, j + 1, Nat.succ_pos i, Nat.succ_lt_succ hij, ?_⟩
    obtain ⟨l, hl, hl2⟩ := List.sublistForall₂_iff.mp hsub
    rw [List.forall₂_eq_eq_eq] at hl
    rw [hl]
    exact hl2
  by_contra h
  push Not at h
  choose z hz using h
  have hzbad (N : ℕ) : Bad N (extend (z N)) := by
    intro i j hi0 hij hj hsub
    have hi : 2 * i < N := by omega
    apply hz N i j hi0 hij hj
    rw [← seg_ext (z N) hi, ← seg_ext (z N) hj]
    exact hsub
  have hTn (N : ℕ) : (T N).Nonempty := by
    refine ⟨extend (z N), ?_⟩
    exact hzbad N
  have hTanti {M N : ℕ} (hMN : M ≤ N) : T N ⊆ T M := by
    intro x hx
    change Bad M x
    change Bad N x at hx
    intro i j hi0 hij hj
    exact hx i j hi0 hij (by omega)
  have hTi : (⋂ N, T N).Nonempty := by
    by_contra hTi
    have hcov : (Set.univ : Set (ℕ → Fin 3)) ⊆ ⋃ N, (T N)ᶜ := by
      intro y _
      have hyi : y ∉ ⋂ N, T N := by
        intro hym
        exact hTi ⟨y, hym⟩
      have hex : ∃ N, y ∉ T N := by
        simpa only [Set.mem_iInter, not_forall] using hyi
      obtain ⟨N, hN⟩ := hex
      exact Set.mem_iUnion.mpr ⟨N, hN⟩
    obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subcover
      (fun N : ℕ => (T N)ᶜ) (fun N => (hclosed N).isOpen_compl) hcov
    let M := u.sup id
    obtain ⟨y, hy⟩ := hTn M
    have hyu : y ∈ ⋃ N ∈ u, (T N)ᶜ := hu (Set.mem_univ y)
    obtain ⟨N, hNu, hyN⟩ := Set.mem_iUnion₂.mp hyu
    apply hyN
    apply hTanti _ hy
    dsimp [M]
    exact Finset.le_sup (f := id) hNu
  obtain ⟨x, hx⟩ := hTi
  have hxBad (N : ℕ) : Bad N x := by
    have hxN : x ∈ T N := Set.mem_iInter.mp hx N
    exact hxN
  obtain ⟨i, j, hi0, hij, hsub⟩ := higman x
  exact hxBad (2 * j + 1) i j hi0 hij (by omega) hsub
