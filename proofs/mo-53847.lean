import OMAStatements.S_mo_53847
import Mathlib

/-!
Part 1: an injective map F from subsets of N -> R to continuous self-maps of a separable metric
space T would give an injective map from subsets of N -> R to N -> R, recording the distances
from F u (x m) to x n along a dense sequence x (continuous maps agreeing on a dense set are
equal). This contradicts Cantor's theorem.
Part 2: s acts on the star by sending the edge point t at a to the edge point t at s * a; this is
the restriction of a continuous linear map of A -> R, fixes the root and maps vertices to
vertices, and is faithful because of the point at distance 1 along the edge of the unit.
-/

open OMA.S_mo_53847 in
theorem OMA.solution : type_of% @OMA.S_mo_53847.main := by
  refine ⟨?_, ?_⟩
  · intro T _ _ r V hact
    obtain ⟨F, hF, -, -⟩ := hact
    have : Nonempty T := ⟨r⟩
    let x := TopologicalSpace.denseSeq T
    have hx : DenseRange x := TopologicalSpace.denseRange_denseSeq T
    let Φ : Set (ℕ → ℝ) → (ℕ → ℝ) := fun u k =>
      dist (F u (x (Nat.unpair k).1)) (x (Nat.unpair k).2)
    apply Function.cantor_injective Φ
    intro u u' h
    apply hF
    have key : ∀ m, F u (x m) = F u' (x m) := by
      intro m
      have hd : ∀ n, dist (F u (x m)) (x n) = dist (F u' (x m)) (x n) := by
        intro n
        have := congrFun h (Nat.pair m n)
        simp only [Φ, Nat.unpair_pair] at this
        exact this
      apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨n, hn⟩ := hx.exists_dist_lt (F u (x m)) (half_pos hε)
      have h3 := dist_triangle_right (F u (x m)) (F u' (x m)) (x n)
      rw [← hd n] at h3
      linarith
    exact ContinuousMap.coe_injective
      (hx.equalizer (F u).continuous (F u').continuous (funext key))
  · intro S _ _ _
    let L : S → (WithOne S → ℝ) → (WithOne S → ℝ) := fun s w b =>
      ∑ a, if (s : WithOne S) * a = b then w a else 0
    have hL : ∀ s a t, L s (Pi.single a t) = Pi.single ((s : WithOne S) * a) t := by
      intro s a t
      funext b
      simp only [L]
      rw [Finset.sum_eq_single a]
      · by_cases hb : (s : WithOne S) * a = b
        · subst hb
          simp
        · rw [if_neg hb, Pi.single_eq_of_ne (Ne.symm hb)]
      · intro a' _ ha'
        rw [Pi.single_eq_of_ne ha']
        simp
      · intro h
        exact absurd (Finset.mem_univ a) h
    have hLc : ∀ s, Continuous (L s) := by
      intro s
      apply continuous_pi
      intro b
      apply continuous_finsetSum
      intro a _
      exact continuous_if_const _ (fun _ => continuous_apply a) (fun _ => continuous_const)
    have hmem : ∀ s (v : UnitStar (WithOne S)), L s v.val ∈ UnitStar (WithOne S) := by
      intro s v
      obtain ⟨a, t, ht, hv⟩ := v.2
      rw [hv, hL]
      exact ⟨_, t, ht, rfl⟩
    let F : S → C(UnitStar (WithOne S), UnitStar (WithOne S)) := fun s =>
      ⟨fun v => ⟨L s v.val, hmem s v⟩, ((hLc s).comp continuous_subtype_val).subtype_mk _⟩
    let r : UnitStar (WithOne S) := ⟨0, 1, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    let p : UnitStar (WithOne S) := ⟨Pi.single 1 1, 1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hinj : Function.Injective F := by
      intro s s' h
      have e : L s (Pi.single 1 1) = L s' (Pi.single 1 1) :=
        congrArg Subtype.val (DFunLike.congr_fun h p)
      rw [hL, hL, mul_one, mul_one] at e
      have e2 := congrFun e (s : WithOne S)
      rw [Pi.single_eq_same, Pi.single_apply] at e2
      split_ifs at e2 with hc
      · exact WithOne.coe_injective hc
      · exact absurd e2 one_ne_zero
    have hmul : ∀ s t, F (s * t) = (F s).comp (F t) := by
      intro s t
      refine ContinuousMap.ext fun v => Subtype.ext ?_
      obtain ⟨a, u, -, hv⟩ := v.2
      show L (s * t) v.val = L s (L t v.val)
      rw [hv, hL, hL, hL, WithOne.coe_mul, mul_assoc]
    have h0 : ∀ s, L s 0 = 0 := by
      intro s
      have := hL s 1 0
      rw [Pi.single_zero, Pi.single_zero] at this
      exact this
    have hroot : ∀ s, F s r = r := fun s => Subtype.ext (h0 s)
    have hverts : ∀ s, Set.MapsTo (F s) {v | StarVertex v.val} {v | StarVertex v.val} := by
      intro s v hv
      show StarVertex (L s v.val)
      rcases hv with hz | ⟨a, ha⟩
      · exact Or.inl (by rw [hz, h0])
      · exact Or.inr ⟨_, by rw [ha, hL]⟩
    exact ⟨r, rfl, F, hinj, hmul, fun s => ⟨hroot s, hverts s⟩⟩
