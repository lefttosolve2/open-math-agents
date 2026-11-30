import FormalConjectures.ErdosProblems.«673»

/-! Shorter proof of Tao's bound for Erdős Problem 673. -/

theorem OMA.solution : type_of% @Erdos673.erdos_673.variants.tao := by
  intro n m hn hm hmn
  let d := Nat.nth (· ∣ n)
  let r := Nat.count (· ∣ n)
  have hs : Set.ofPred (· ∣ n) = n.divisors := by ext; simp [hn.ne']
  have hf : (Set.ofPred (· ∣ n)).Finite := hs ▸ n.divisors.finite_toSet
  have hc : hf.toFinset = n.divisors := by ext; simp [hs]
  have ho {i j} (h : i ≤ j) (hj : j < n.divisors.card) : d i ≤ d j :=
    Nat.nth_le_nth_of_lt_card hf h (hc.symm ▸ hj)
  have hG : Erdos673.G n = ∑ i ∈ Finset.range (n.divisors.card - 1), (d i : ℝ) / d (i + 1) :=
    Fin.sum_univ_eq_sum_range (fun i => (d i : ℝ) / d (i + 1)) (n.divisors.card - 1)
  rw [hG]
  constructor
  · have hd {a} (ha : a ∈ (n / m).divisors) : a ∣ n :=
      (Nat.mem_divisors.mp ha).1.trans (Nat.div_dvd_of_dvd hmn)
    have hmd {a} (ha : a ∈ (n / m).divisors) : m * a ∣ n :=
      Nat.mul_div_cancel' hmn ▸ Nat.mul_dvd_mul_left m (Nat.mem_divisors.mp ha).1
    have hnx {a} (ha : a ∈ (n / m).divisors) : r a + 1 ≤ r (m * a) ∧ r (m * a) < n.divisors.card :=
      ⟨Nat.count_strict_mono (hd ha) (lt_mul_of_one_lt_left (Nat.pos_of_dvd_of_pos (hd ha) hn) hm),
        hc ▸ Nat.count_lt_card hf (hmd ha)⟩
    have atR {a} (ha : a ∣ n) : d (r a) = a := Nat.nth_count ha
    calc ((n / m).divisors.card : ℝ) / m
        = ∑ _ ∈ (n / m).divisors, (1 : ℝ) / m := by simp [div_eq_mul_inv]
      _ ≤ ∑ a ∈ (n / m).divisors, (d (r a) : ℝ) / d (r a + 1) := Finset.sum_le_sum fun a ha => by
          obtain ⟨h1, h2⟩ := hnx ha
          have hle := ho h1 h2; rw [atR (hmd ha)] at hle
          have hdvd : d (r a + 1) ∣ n := Nat.nth_mem_of_lt_card hf (by rw [hc]; omega)
          have hp : (0 : ℝ) < d (r a + 1) := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hn
          rw [atR (hd ha), div_le_div_iff₀ (by positivity) hp]
          simpa [mul_comm] using (show (d (r a + 1) : ℝ) ≤ m * a by exact_mod_cast hle)
      _ = ∑ i ∈ (n / m).divisors.image r, (d i : ℝ) / d (i + 1) :=
          (Finset.sum_image (f := fun i => (d i : ℝ) / d (i + 1)) (g := r)
            fun a ha b hb h => by rw [← atR (hd ha), ← atR (hd hb), h]).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi; have := hnx ha; simp; omega)
          (fun _ _ _ => by positivity)
  · exact (Finset.sum_le_sum fun i hi => div_le_one_of_le₀
      (by exact_mod_cast ho (Nat.le_succ i) (by simp at hi; omega)) (by positivity)).trans (by simp)
