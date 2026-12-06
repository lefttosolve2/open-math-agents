import FormalConjectures.ErdosProblems.«1186»

open Finset Filter

theorem OMA.solution : type_of% @Erdos1186.erdos_1186.variants.probabilistic := by
  classical
  intro k hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpos : (0 : ℝ) < ((k : ℝ) - 1) * 2 ^ k := by positivity
  have hbound (n : ℕ) : (Erdos1186.minMonoCount k n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (((k : ℝ) - 1) * 2 ^ k) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; omega
    let ext (g : Fin (n + 1) → Bool) (x : ℕ) : Bool := if h : x < n + 1 then g ⟨x, h⟩ else true
    let aps := (Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ => p.1 + (k - 1) * p.2 ≤ n
    have hmono (p : ℕ × ℕ) (hp : p ∈ aps) :
        (univ.filter fun g : Fin (n + 1) → Bool => ∀ i < k, ext g (p.1 + i * p.2) = ext g p.1).card * 2 ^ k ≤
          2 * 2 ^ (n + 1) := by
      simp only [aps, mem_filter, mem_product, mem_Icc] at hp
      have hlt (i : Fin k) : p.1 + (i : ℕ) * p.2 < n + 1 := by
        have := Nat.mul_le_mul_right p.2 (show (i : ℕ) ≤ k - 1 by have := i.2; omega); omega
      let S : Finset (Fin (n + 1)) := univ.image fun i : Fin k => ⟨p.1 + i * p.2, hlt i⟩
      have hSc : S.card = k := by
        rw [card_image_of_injective, card_univ, Fintype.card_fin]
        intro i j hij; simp only [Fin.mk.injEq] at hij
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp.1.2.1 (by omega))
      have hcard : (univ.filter fun g : Fin (n + 1) → Bool =>
          ∀ i < k, ext g (p.1 + i * p.2) = ext g p.1).card ≤ 2 * 2 ^ (n + 1 - k) := by
        have hle := card_le_card_of_injOn
          (s := univ.filter fun g : Fin (n + 1) → Bool => ∀ i < k, ext g (p.1 + i * p.2) = ext g p.1)
          (t := (univ : Finset (Bool × ({x : Fin (n + 1) // x ∉ S} → Bool))))
          (fun g => (g ⟨p.1, by omega⟩, fun j => g j.1)) (fun _ _ => mem_univ _) fun g hg g' hg' h => by
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hg hg' h
            funext x; by_cases hx : x ∈ S
            · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
              have e1 := hg i i.2; have e2 := hg' i i.2
              simp only [ext, dif_pos (hlt i), dif_pos (show p.1 < n + 1 by omega)] at e1 e2
              rw [e1, e2, h.1]
            · exact congrFun h.2 ⟨x, hx⟩
        simpa [Fintype.card_subtype_compl, hSc] using hle
      have hkn : k ≤ n + 1 := by simpa [hSc] using card_le_univ S
      calc _ ≤ 2 * 2 ^ (n + 1 - k) * 2 ^ k := Nat.mul_le_mul_right _ hcard
        _ = 2 * 2 ^ (n + 1) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
    have htot : 2 ^ (n + 1) * (Erdos1186.minMonoCount k n * 2 ^ k) ≤ 2 ^ (n + 1) * (aps.card * 2) := by
      calc _ = (∑ _g : Fin (n + 1) → Bool, Erdos1186.minMonoCount k n) * 2 ^ k := by simp [mul_assoc]
        _ ≤ (∑ g : Fin (n + 1) → Bool, Erdos1186.monoCount k n (ext g)) * 2 ^ k :=
            Nat.mul_le_mul_right _ (sum_le_sum fun g _ => Erdos1186.minMonoCount_le k n (ext g))
        _ = ∑ p ∈ aps, (univ.filter fun g : Fin (n + 1) → Bool => ∀ i < k, ext g (p.1 + i * p.2) = ext g p.1).card * 2 ^ k := by
            simp_rw [Erdos1186.monoCount, ← filter_filter, card_filter]; rw [sum_comm, sum_mul]
        _ ≤ ∑ _p ∈ aps, 2 * 2 ^ (n + 1) := sum_le_sum hmono
        _ = 2 ^ (n + 1) * (aps.card * 2) := by rw [sum_const, smul_eq_mul]; ring
    have haps : aps.card * (k - 1) * 2 ≤ n * n := by
      have hsub : aps ⊆ (Icc 1 n).biUnion fun a => (Icc 1 ((n - a) / (k - 1))).image (a, ·) := fun ⟨a, d⟩ hp => by
        simp only [aps, mem_filter, mem_product, mem_Icc] at hp
        exact mem_biUnion.2 ⟨a, mem_Icc.2 hp.1.1, mem_image.2 ⟨d, mem_Icc.2 ⟨hp.1.2.1,
          Nat.le_div_iff_mul_le (by omega) |>.2 (by rw [mul_comm]; omega)⟩, rfl⟩⟩
      have hsum : (∑ a ∈ Icc 1 n, (n - a)) * 2 ≤ n * n := by
        have : ∀ m, (∑ a ∈ Icc 1 m, (m - a)) * 2 = m * (m - 1) := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) from by ext x; simp; omega,
              sum_insert (by simp), Nat.sub_self, zero_add]
            have h1 : ∑ a ∈ Icc 1 m, (m + 1 - a) = ∑ a ∈ Icc 1 m, (m - a + 1) :=
              sum_congr rfl fun a ha => by rw [mem_Icc] at ha; omega
            rw [h1, sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_mul, ih]
            cases m <;> simp <;> ring
        rw [this n]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
      calc aps.card * (k - 1) * 2
          ≤ (∑ a ∈ Icc 1 n, ((Icc 1 ((n - a) / (k - 1))).image (a, ·)).card) * (k - 1) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le))
        _ ≤ (∑ a ∈ Icc 1 n, (n - a) / (k - 1) * (k - 1)) * 2 := by
            rw [sum_mul]; exact Nat.mul_le_mul_right 2 (sum_le_sum fun a _ =>
              Nat.mul_le_mul_right _ (card_image_le.trans (by simp)))
        _ ≤ (∑ a ∈ Icc 1 n, (n - a)) * 2 := Nat.mul_le_mul_right 2 (sum_le_sum fun a _ => Nat.div_mul_le_self _ _)
        _ ≤ n * n := hsum
    have hnat : Erdos1186.minMonoCount k n * 2 ^ k * (k - 1) ≤ n * n :=
      (Nat.mul_le_mul_right (k - 1) (Nat.le_of_mul_le_mul_left htot (by positivity))).trans (by linarith)
    have hR : (Erdos1186.minMonoCount k n : ℝ) * 2 ^ k * ((k : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
      have h' : ((Erdos1186.minMonoCount k n * 2 ^ k * (k - 1) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, ← sq] at h'
      exact h'
    rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith
  exact liminf_le_of_le ⟨0, eventually_map.2 (.of_forall fun _ => by positivity)⟩
    fun _ hb => let ⟨n, hn⟩ := hb.exists; hn.trans (hbound n)
