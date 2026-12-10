import OMAStatements.S_mo_218543

open OMA.S_mo_218543

namespace OMA.P_mo_218543

private lemma part1 {n : ℕ} (m b : Fin n → ℝ) (u v : Fin n → Bool)
    (h : AboveEdge m b u v) : level u = level v + 1 := by
  rcases h with ⟨_, _, k, huk, hvk, hother⟩
  unfold level
  have hset : (Finset.univ.filter fun i : Fin n => u i = true) =
      insert k (Finset.univ.filter fun i : Fin n => v i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hik : i = k
    · subst hik
      simp [huk]
    · simp [hik, hother i hik]
  have hnotmem : k ∉ (Finset.univ.filter fun i : Fin n => v i = true) := by
    simp [hvk]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private lemma part2 {n : ℕ} (m b : Fin n → ℝ) (u v : Fin n → Bool) (L : ℕ)
    (hp : DirPath m b u v L) : level u = level v + L := by
  induction hp with
  | refl u => simp
  | step hedge _ ih =>
      have h1 := part1 m b _ _ hedge
      omega

private lemma part3 {n : ℕ} (m b : Fin n → ℝ) (u : Fin n → Bool) (L : ℕ)
    (hL : 0 < L) : ¬ DirPath m b u u L := by
  intro hp
  have h := part2 m b u u L hp
  omega

private lemma part4 {n : ℕ} (m b : Fin n → ℝ) :
    IsRealized m b (topCell n) ∧
    IsRealized m b (botCell n) ∧
    (∀ u, ¬ AboveEdge m b u (topCell n)) ∧
    (∀ v, ¬ AboveEdge m b (botCell n) v) ∧
    (∀ L, DirPath m b (topCell n) (botCell n) L → L = n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, (∑ i : Fin n, |b i|) + 1, ?_⟩
    intro i
    refine ⟨fun _ => ?_, fun h => by simp [topCell] at h⟩
    have hle : b i ≤ |b i| := le_abs_self (b i)
    have hsum : |b i| ≤ ∑ j : Fin n, |b j| :=
      Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  · refine ⟨0, -(∑ i : Fin n, |b i|) - 1, ?_⟩
    intro i
    refine ⟨fun h => by simp [botCell] at h, fun _ => ?_⟩
    have hle : -|b i| ≤ b i := neg_abs_le (b i)
    have hsum : |b i| ≤ ∑ j : Fin n, |b j| :=
      Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  · intro u hedge
    rcases hedge with ⟨_, _, k, _, hvk, _⟩
    simp [topCell] at hvk
  · intro v hedge
    rcases hedge with ⟨_, _, k, huk, _, _⟩
    simp [botCell] at huk
  · intro L hp
    have h := part2 m b (topCell n) (botCell n) L hp
    have htop : level (topCell n) = n := by
      simp [level, topCell]
    have hbot : level (botCell n) = 0 := by
      simp [level, botCell]
    omega

end OMA.P_mo_218543

theorem OMA.solution : type_of% @OMA.S_mo_218543.main :=
  ⟨fun m b u v h => OMA.P_mo_218543.part1 m b u v h,
   fun m b u v L hp => OMA.P_mo_218543.part2 m b u v L hp,
   fun m b u L hL => OMA.P_mo_218543.part3 m b u L hL,
   fun m b => OMA.P_mo_218543.part4 m b⟩
