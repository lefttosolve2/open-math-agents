import OMAStatements.S_oeis_a330154

namespace OMA.S_oeis_a330154

open Finset
open Relation

private theorem noPathFromFuture {n i : ℕ} {previous : Fin n → ℕ} (hi : n < i) :
    ¬ ReflTransGen (earlierEdge previous) i n := by
  intro path
  rcases path.cases_head with heq | ⟨j, ⟨hij, _⟩, _⟩
  · omega
  · omega

private theorem candidates_nonempty {n : ℕ} (previous : Fin n → ℕ) :
    {value | admissible previous value}.Nonempty := by
  let total := ∑ i : Fin n, (previous i + target i (previous i))
  let v := 2 * (n + total + 2)
  have hv : ¬ v.Prime := by
    intro hp
    have hd : 2 ∣ v := dvd_mul_right 2 _
    rcases (Nat.dvd_prime hp).mp hd with heq | heq <;> dsimp [v] at * <;> omega
  have htarget : target n v = n + v := if_neg hv
  have hbound (i : Fin n) : previous i + target i (previous i) ≤ total :=
    single_le_sum (fun j _ => Nat.zero_le (previous j + target j (previous j)))
      (mem_univ i)
  refine ⟨v, ?_⟩
  change admissible previous v
  refine ⟨by dsimp [v]; omega, fun hp => (hv hp).elim, ?_, ?_, ?_, ?_⟩
  · intro i
    have := hbound i
    dsimp [v]
    omega
  · rw [htarget]
    dsimp [v]
    omega
  · intro i
    have := hbound i
    rw [htarget]
    dsimp [v]
    omega
  · apply noPathFromFuture
    rw [htarget]
    dsimp [v]
    omega

private theorem sequence_admissible (n : ℕ) :
    admissible (fun i : Fin n => sequence i) (sequence n) := by
  conv =>
    arg 2
    rw [sequence]
  exact Nat.sInf_mem (candidates_nonempty _)

private theorem sequence_le {n v : ℕ}
    (hv : admissible (fun i : Fin n => sequence i) v) : sequence n ≤ v := by
  rw [sequence]
  exact Nat.sInf_le hv

private theorem sequence_pos (n : ℕ) : 0 < sequence n :=
  (sequence_admissible n).1

private theorem values_injective : Function.Injective sequence := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((sequence_admissible j).2.2.1 ⟨i, hlt⟩ hij)
  · exact heq
  · exact False.elim ((sequence_admissible i).2.2.1 ⟨j, hgt⟩ hij.symm)

private noncomputable def jump (i : ℕ) : ℕ := target i (sequence i)

private theorem jumps_injective : Function.Injective jump := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((sequence_admissible j).2.2.2.2.1 ⟨i, hlt⟩ hij)
  · exact heq
  · exact False.elim ((sequence_admissible i).2.2.2.2.1 ⟨j, hgt⟩ hij.symm)

private theorem eventually_large (k : ℕ) :
    ∃ B : ℕ, ∀ n, B ≤ n → k < sequence n := by
  induction k with
  | zero => exact ⟨0, fun n _ => sequence_pos n⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases existsValue : ∃ i, sequence i = k + 1
    · obtain ⟨i, hi⟩ := existsValue
      refine ⟨max B (i + 1), fun n hn => ?_⟩
      have hnB := hB n (le_trans (le_max_left _ _) hn)
      have hni : i + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hne : sequence n ≠ k + 1 := by
        intro heq
        have := values_injective (heq.trans hi.symm)
        omega
      omega
    · exact ⟨B, fun n hn => by
        have hlt := hB n hn
        have hne : sequence n ≠ k + 1 := fun heq => existsValue ⟨n, heq⟩
        omega⟩

private noncomputable def received (N : ℕ) : Finset ℕ := (range N).image jump

private noncomputable def crossing (N : ℕ) : Finset ℕ :=
  (range N).filter fun i => N ≤ jump i

private noncomputable def primeSources (N : ℕ) : Finset ℕ :=
  (range N).filter fun i => (sequence i).Prime

private theorem card_primeSources (N : ℕ) :
    (primeSources N).card ≤ N.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine card_le_card_of_injOn sequence ?_ values_injective.injOn
  intro i hi
  change i ∈ primeSources N at hi
  have ⟨hiN, hprime⟩ := mem_filter.mp hi
  have hle := (sequence_admissible i).2.1 hprime
  exact Nat.mem_primesLE.mpr ⟨hle.trans (le_of_lt (mem_range.mp hiN)), hprime⟩

private theorem card_crossing (N : ℕ) :
    (crossing N).card = (range N \ received N).card := by
  have hdiff := card_sdiff_add_card_inter (range N) (received N)
  have hcount := card_filter_add_card_filter_not (s := range N) (p := fun i => N ≤ jump i)
  have heq : ((range N).filter (fun i => ¬ N ≤ jump i)).image jump =
      range N ∩ received N := by
    ext j
    simp only [received, mem_image, mem_filter, mem_range, mem_inter, not_le]
    constructor
    · rintro ⟨i, ⟨hi, hij⟩, rfl⟩
      exact ⟨hij, i, hi, rfl⟩
    · rintro ⟨hj, i, hi, rfl⟩
      exact ⟨i, ⟨hi, hj⟩, rfl⟩
  have hcard := congrArg Finset.card heq
  rw [card_image_of_injective _ jumps_injective] at hcard
  change (crossing N).card + _ = _ at hcount
  omega

private theorem received_of_omitted {k B N j : ℕ} (hk : 0 < k)
    (omits : ∀ n, sequence n ≠ k)
    (large : ∀ n, B ≤ n → k < sequence n)
    (hj : B + k + 1 ≤ j) (hjN : j + k < N) (hjnp : ¬ (sequence j).Prime) :
    j ∈ received N := by
  by_contra hmissing
  have unused (n : ℕ) (hn : n < N) (i : Fin n) : jump i ≠ j := by
    intro heq
    exact hmissing (mem_image.mpr ⟨i, mem_range.mpr (i.isLt.trans hn), heq⟩)
  have attempt (n : ℕ) (hn : n < N) (hnB : B ≤ n)
      (ht : target n k = j) (hbound : k.Prime → k ≤ n)
      (hnoloop : ¬ ReflTransGen (earlierEdge (fun i : Fin n => sequence i)) j n) :
      False := by
    apply (not_le_of_gt (large n hnB))
    apply sequence_le
    refine ⟨hk, hbound, fun i => omits i, by omega, ?_, ?_⟩
    · intro i
      rw [ht]
      exact unused n hn i
    · rw [ht]
      exact hnoloop
  by_cases hp : k.Prime
  · let n := j + k
    apply attempt n hjN (by dsimp [n]; omega) (by simp [target, hp, n])
      (by dsimp [n]; omega)
    intro path
    rcases path.cases_head with heq | ⟨m, ⟨_, hm⟩, rest⟩
    · dsimp [n] at heq
      omega
    · have hlarge := large j (by omega)
      simp only [target, if_neg hjnp] at hm
      exact noPathFromFuture (n := n) (i := m) (by dsimp [n]; omega) rest
  · let n := j - k
    have ht : target n k = j := by
      simp [target, hp, n]
      omega
    apply attempt n (by dsimp [n]; omega) (by dsimp [n]; omega) ht
      (fun h => (hp h).elim)
    exact noPathFromFuture (by dsimp [n]; omega)

private theorem crossing_upper {k B : ℕ} (hk : 0 < k)
    (omits : ∀ n, sequence n ≠ k)
    (large : ∀ n, B ≤ n → k < sequence n) (N : ℕ) :
    (crossing N).card ≤ B + 2 * k + 1 + N.primeCounting := by
  rw [card_crossing]
  calc
    (range N \ received N).card ≤
        (range (B + k + 1) ∪ Ico (N - k) N ∪ primeSources N).card := by
      apply card_le_card
      intro j hj
      have ⟨hjN, hmissing⟩ := mem_sdiff.mp hj
      have hlt := mem_range.mp hjN
      simp only [mem_union, mem_range, Finset.mem_Ico, primeSources, mem_filter]
      by_cases hsmall : j < B + k + 1
      · exact Or.inl (Or.inl hsmall)
      by_cases hlate : N - k ≤ j
      · exact Or.inl (Or.inr ⟨hlate, hlt⟩)
      by_cases hp : (sequence j).Prime
      · exact Or.inr ⟨hlt, hp⟩
      exact False.elim (hmissing (received_of_omitted hk omits large (by omega) (by omega) hp))
    _ ≤ B + 2 * k + 1 + N.primeCounting := by
      have h₁ := card_union_le (range (B + k + 1) ∪ Ico (N - k) N) (primeSources N)
      have h₂ := card_union_le (range (B + k + 1)) (Ico (N - k) N)
      have hp := card_primeSources N
      simp only [card_range, Nat.card_Ico] at h₂
      omega

private theorem crossing_lower (L : ℕ) :
    3 * L ≤ L + (3 * L).primeCounting +
      (crossing L).card + (crossing (2 * L)).card + (crossing (3 * L)).card := by
  let small := (range (3 * L)).filter fun i => sequence i ≤ L
  have hsmall : small.card ≤ L := by
    calc
      small.card ≤ (Ico 1 (L + 1)).card := by
        refine card_le_card_of_injOn sequence ?_ values_injective.injOn
        intro i hi
        change i ∈ small at hi
        exact Finset.mem_Ico.mpr ⟨sequence_pos i, Nat.lt_succ_of_le (mem_filter.mp hi).2⟩
      _ = L := by simp
  have hcover : range (3 * L) ⊆
      small ∪ primeSources (3 * L) ∪ crossing L ∪ crossing (2 * L) ∪ crossing (3 * L) := by
    intro i hi
    have hi₃ := mem_range.mp hi
    by_cases hs : sequence i ≤ L
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hi, hs⟩))))
    by_cases hp : (sequence i).Prime
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨hi, hp⟩))))
    have hstep : jump i = i + sequence i := if_neg hp
    by_cases hi₁ : i < L
    · exact mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hi₁, by omega⟩)))
    by_cases hi₂ : i < 2 * L
    · exact mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hi₂, by omega⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, by omega⟩)
  have hcard := card_le_card hcover
  have h₁ := card_union_le small (primeSources (3 * L))
  have h₂ := card_union_le (small ∪ primeSources (3 * L)) (crossing L)
  have h₃ := card_union_le (small ∪ primeSources (3 * L) ∪ crossing L) (crossing (2 * L))
  have h₄ := card_union_le (small ∪ primeSources (3 * L) ∪ crossing L ∪ crossing (2 * L))
    (crossing (3 * L))
  have hp := card_primeSources (3 * L)
  rw [card_range] at hcard
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem totient_modulus : Nat.totient 2310 = 480 := by decide

private theorem prime_bound (N : ℕ) :
    2310 * N.primeCounting ≤ 480 * N + 2310 * ((2310 : ℕ).primeCounting + 480) := by
  by_cases hN : 2310 ≤ N
  · have h := Nat.primeCounting_add_le (a := 2310) (k := 2310)
      (by decide) (by decide) (N - 2310)
    rw [totient_modulus, show 2310 + (N - 2310) = N by omega] at h
    have hd := Nat.div_mul_le_self (N - 2310) 2310
    omega
  · have h := Nat.monotone_primeCounting (show N ≤ 2310 by omega)
    omega

end OMA.S_oeis_a330154

open OMA.S_oeis_a330154 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330154.main := by
  refine ⟨values_injective, fun k hk => ?_⟩
  by_contra h
  have omits (n : ℕ) : sequence n ≠ k := fun heq => h ⟨n, heq⟩
  obtain ⟨B, large⟩ := eventually_large k
  let C := B + 2 * k + 1
  let D := 2310 * ((2310 : ℕ).primeCounting + 480)
  let L := 2310 * C + 4 * D + 1
  have low := crossing_lower L
  have up₁ := crossing_upper hk omits large L
  have up₂ := crossing_upper hk omits large (2 * L)
  have up₃ := crossing_upper hk omits large (3 * L)
  have p₁ := prime_bound L
  have p₂ := prime_bound (2 * L)
  have p₃ := prime_bound (3 * L)
  change _ ≤ C + _ at up₁ up₂ up₃
  change _ ≤ _ + D at p₁ p₂ p₃
  have hl : L = 2310 * C + 4 * D + 1 := rfl
  omega
