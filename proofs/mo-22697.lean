import OMAStatements.S_mo_22697

open OMA.S_mo_22697
open scoped NNReal

theorem key22697 (d : ℕ) (hd : 0 < d) (g : ℝ≥0 → ℝ) (K : ℝ)
    (hg : ∀ t, 0 < g t)
    (hs2 : ∀ x y : Fin d → ℤ, Summable (fun z => g (latticeNorm (x-z)) * g (latticeNorm (z-y))))
    (hle : ∀ x y : Fin d → ℤ, (∑' z, g (latticeNorm (x-z)) * g (latticeNorm (z-y))) ≤
      K * g (latticeNorm (x-y))) (n : ℕ) (s : Finset ℤ) :
    ∑ k ∈ s, g ((((n+1:ℕ):ℤ) - k).natAbs : ℝ≥0) * g (k.natAbs : ℝ≥0) ≤ K * g ((n+1:ℕ) : ℝ≥0) := by
  set i0 : Fin d := ⟨0, hd⟩
  have hn : ∀ v : ℤ, latticeNorm (Pi.single i0 v : Fin d → ℤ) = v.natAbs := by
    intro v
    unfold latticeNorm
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  let e : ℤ → (Fin d → ℤ) := fun k => Pi.single i0 k
  have he : Function.Injective e := fun a b h => by simpa [e] using congrFun h i0
  calc ∑ k ∈ s, g ((((n+1:ℕ):ℤ) - k).natAbs : ℝ≥0) * g (k.natAbs : ℝ≥0)
      = ∑ z ∈ s.map ⟨e, he⟩, g (latticeNorm (e ((n+1:ℕ):ℤ) - z)) * g (latticeNorm (z - 0)) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [Function.Embedding.coeFn_mk, e, sub_zero, ← Pi.single_sub, hn]
    _ ≤ ∑' z, g (latticeNorm (e ((n+1:ℕ):ℤ) - z)) * g (latticeNorm (z - 0)) :=
        Summable.sum_le_tsum _ (fun z _ => (mul_pos (hg _) (hg _)).le) (hs2 _ _)
    _ ≤ K * g (latticeNorm (e ((n+1:ℕ):ℤ) - 0)) := hle _ _
    _ = K * g ((n+1:ℕ) : ℝ≥0) := by
        simp only [e, sub_zero, hn, Int.natAbs_natCast]

theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hg hK _hs1 hs2 hle
  have key := key22697 d hd g K hg hs2 hle
  -- part 1
  have h1 : 2 * g 0 < K := by
    have h3 := key 0 {0, 1, 2}
    norm_num [Finset.sum_insert] at h3
    nlinarith [mul_pos (hg 1) (hg 2), hg 1, hg 0]
  refine ⟨h1, ?_, ?_⟩
  · intro n
    have h := key n {(n:ℤ)}
    simp only [Finset.sum_singleton, Int.natAbs_natCast] at h
    have e1 : (((n + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs = 1 := by push_cast; simp
    rw [e1, Nat.cast_one] at h
    rw [div_le_div_iff₀ hK (hg _)]
    linarith [h]
  · set a : ℕ → ℝ := fun k => g (k : ℝ≥0) with ha
    set D : ℝ := K - 2 * g 0 with hDdef
    have hD : 0 < D := by rw [hDdef]; linarith
    have apos : ∀ k, 0 < a k := fun k => hg _
    have a0 : a 0 = g 0 := by simp [a]
    have a1 : a 1 = g 1 := by simp [a]
    have keyR : ∀ n, ∑ k ∈ Finset.range (n+2), a (n+1-k) * a k ≤ K * a (n+1) := by
      intro n
      have := key n ((Finset.range (n+2)).map Nat.castEmbedding)
      rw [Finset.sum_map] at this
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k hk => ?_))) this
      have hk' : k ≤ n+1 := by simp at hk; omega
      simp only [Nat.castEmbedding_apply, a]
      rw [← Nat.cast_sub hk', Int.natAbs_natCast, Int.natAbs_natCast]
    have P : ∀ n, (catalan n : ℝ) * g 1 ^ (n+1) ≤ a (n+1) * D ^ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        cases n with
        | zero => simp [catalan_zero, a1]
        | succ m =>
          set S : ℝ := ∑ k ∈ Finset.range (m+1), a (m-k+1) * a (k+1) with hSdef
          have hS : S + 2 * a 0 * a (m+2) ≤ K * a (m+2) := by
            have hR := keyR (m+1)
            rw [Finset.sum_range_succ', Finset.sum_range_succ] at hR
            have e1 : ∑ k ∈ Finset.range (m+1), a (m+1+1-(k+1)) * a (k+1) = S := by
              refine Finset.sum_congr rfl (fun k hk => ?_)
              have hk' : k < m+1 := by simpa using hk
              have : m+1+1-(k+1) = m-k+1 := by omega
              rw [this]
            rw [e1] at hR
            simp only [Nat.sub_self, Nat.sub_zero] at hR
            linarith [hR]
          have hS2 : S ≤ D * a (m+2) := by rw [hDdef, ← a0]; linarith [hS]
          have hterm : ∀ k ∈ Finset.range (m+1),
              ((catalan k : ℝ) * (catalan (m-k) : ℝ)) * g 1 ^ (m+2) ≤
                (a (m-k+1) * a (k+1)) * D ^ m := by
            intro k hk
            have hk' : k < m+1 := by simpa using hk
            have i1 := ih (m-k) (by omega)
            have i2 := ih k (by omega)
            have hp : g 1 ^ (m+2) = g 1 ^ (m-k+1) * g 1 ^ (k+1) := by
              rw [← pow_add]; congr 1; omega
            have hd : D ^ m = D ^ (m-k) * D ^ k := by
              rw [← pow_add]; congr 1; omega
            rw [hp, hd]
            calc ((catalan k : ℝ) * (catalan (m-k) : ℝ)) * (g 1 ^ (m-k+1) * g 1 ^ (k+1))
                = ((catalan (m-k) : ℝ) * g 1 ^ (m-k+1)) * ((catalan k : ℝ) * g 1 ^ (k+1)) := by
                  ring
              _ ≤ (a (m-k+1) * D ^ (m-k)) * (a (k+1) * D ^ k) :=
                  mul_le_mul i1 i2
                    (mul_nonneg (Nat.cast_nonneg _) (pow_pos (hg 1) _).le)
                    (mul_nonneg (apos _).le (pow_pos hD _).le)
              _ = (a (m-k+1) * a (k+1)) * (D ^ (m-k) * D ^ k) := by ring
          have hcat : (catalan (m+1) : ℝ) =
              ∑ k ∈ Finset.range (m+1), (catalan k : ℝ) * (catalan (m-k) : ℝ) := by
            rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i))]
            push_cast
            rfl
          have hsum := Finset.sum_le_sum hterm
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← hcat, ← hSdef] at hsum
          calc (catalan (m+1) : ℝ) * g 1 ^ (m+1+1) ≤ S * D ^ m := hsum
            _ ≤ (D * a (m+2)) * D ^ m := mul_le_mul_of_nonneg_right hS2 (pow_pos hD _).le
            _ = a (m+1+1) * D ^ (m+1) := by ring
    intro n
    rw [div_le_iff₀ (pow_pos hD n)]
    exact P n
