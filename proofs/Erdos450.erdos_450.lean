import FormalConjectures.ErdosProblems.«450»

/-! Exact window thresholds for integers with a divisor in `(n, 2n)` via `lcm`-periodicity. -/

section
open Finset

private def period (n : ℕ) : ℕ := (Ioo n (2 * n)).lcm id

private lemma period_pos (n : ℕ) : 0 < period n :=
  Nat.pos_of_ne_zero <| lcm_ne_zero_iff.2 fun _ h => by simp only [mem_Ioo, id_eq] at h ⊢; omega

private def block (n x L : ℕ) : ℕ :=
  ((Ioo x (x + L + 1)).filter fun m => ((Ioo n (2 * n)).filter (· ∣ m)).Nonempty).card

private lemma local_eq (n x L : ℕ) : Erdos450.localCount n x (L + 1) = block n x L := by
  classical
  unfold Erdos450.localCount block
  congr 1; ext m; simp [Erdos450.HasMediumDivisor, Finset.Nonempty, Nat.add_assoc, and_assoc]

private lemma block_periodic (n L : ℕ) : Function.Periodic (fun x => block n x L) (period n) := by
  intro x; dsimp only; unfold block; symm
  have hd (d m : ℕ) (h : d ∈ Ioo n (2 * n)) : d ∣ m + period n ↔ d ∣ m :=
    Nat.dvd_add_left (dvd_lcm (f := id) h)
  refine card_bij (fun m _ => m + period n)
    (fun m hm => by
      rw [mem_filter, mem_Ioo] at hm ⊢
      exact ⟨by omega, hm.2.imp fun d h => by rw [mem_filter] at h ⊢; exact ⟨h.1, (hd d m h.1).2 h.2⟩⟩)
    (fun _ _ _ _ h => by omega)
    (fun m hm => by
      rw [mem_filter, mem_Ioo] at hm
      refine ⟨m - period n, ?_, by omega⟩
      rw [mem_filter, mem_Ioo]
      exact ⟨by omega, hm.2.imp fun d h => by
        rw [mem_filter] at h ⊢
        exact ⟨h.1, (hd d (m - period n) h.1).1 (by rw [Nat.sub_add_cancel (by omega)]; exact h.2)⟩⟩)

private lemma block_period_decomp (n x q r : ℕ) :
    block n x (q * period n + r) = q * block n x (period n) + block n x r := by
  have badd (a b : ℕ) : block n x (a + b) = block n x a + block n (x + a) b := by
    unfold block
    rw [← card_union_of_disjoint (disjoint_left.2 fun m h1 h2 => by simp at h1 h2; omega), ← filter_union]
    congr 2; ext m; simp only [mem_union, mem_Ioo]; omega
  induction q with
  | zero => simp
  | succ q ih =>
    have hp : block n (x + period n) (q * period n + r) = block n x (q * period n + r) := block_periodic n _ x
    rw [show (q + 1) * period n + r = period n + (q * period n + r) by ring, badd, hp, ih]
    ring

private noncomputable def cutoff (P r : ℕ) (a b : ℝ) : ℕ∞ :=
  if b ≤ 0 ∧ 0 ≤ a then 0
  else if a ≤ 0 then ⊤
  else ↑((⌈b / a⌉₊ - 1) * P + r + 2)

private lemma cutoff_spec (P r y : ℕ) (hP : 0 < P) (a b : ℝ) :
    cutoff P r a b ≤ (y : ℕ∞) ↔ ∀ q : ℕ, y ≤ q * P + r + 1 → b ≤ (q : ℝ) * a := by
  by_cases h1 : b ≤ 0 ∧ 0 ≤ a
  · simp [cutoff, h1]; exact fun q _ => h1.1.trans (mul_nonneg (Nat.cast_nonneg _) h1.2)
  · by_cases h2 : a ≤ 0
    · simp only [cutoff, if_neg h1, if_pos h2, not_le.2 (ENat.natCast_lt_top y), false_iff, not_forall, not_le]
      rcases h2.lt_or_eq with ha | rfl
      · obtain ⟨k, hk⟩ := exists_nat_gt ((-b) / (-a))
        refine ⟨max y k, by nlinarith [le_max_left y k], ?_⟩
        have hkq : (k : ℝ) ≤ max y k := by exact_mod_cast le_max_right y k
        linarith [(div_lt_iff₀ (neg_pos.2 ha)).1 (hk.trans_le hkq)]
      · refine ⟨y, by nlinarith, ?_⟩; have : ¬ b ≤ 0 := fun hb => h1 ⟨hb, le_rfl⟩; linarith
    · have hap : 0 < a := lt_of_not_ge h2
      have hk : 0 < ⌈b / a⌉₊ := Nat.ceil_pos.2 (div_pos (lt_of_not_ge fun hb => h1 ⟨hb, hap.le⟩) hap)
      have hg (q : ℕ) : ⌈b / a⌉₊ ≤ q ↔ b ≤ (q : ℝ) * a := by rw [Nat.ceil_le, div_le_iff₀ hap]
      simp only [cutoff, if_neg h1, if_neg h2, ENat.natCast_le_natCast]
      refine ⟨fun hy q hq => (hg q).1 (by
          by_contra! hs; have := Nat.mul_le_mul_right P (show q ≤ ⌈b / a⌉₊ - 1 by omega); omega),
        fun h => by by_contra! hs; have := (hg (⌈b / a⌉₊ - 1)).2 (h _ (by omega)); omega⟩

noncomputable def OMA.answer (ε : ℝ) (n : ℕ) : ℕ∞ :=
  let P := period n
  univ.sup fun x : Fin P => univ.sup fun r : Fin P =>
    cutoff P r (ε * P - block n x P) (block n x r - ε * ((r : ℝ) + 1))

private lemma answer_spec (ε : ℝ) (n y : ℕ) :
    OMA.answer ε n ≤ (y : ℕ∞) ↔ ∀ z ≥ y, Erdos450.UniformlySparse ε n z := by
  simp only [OMA.answer, Finset.sup_le_iff, mem_univ, forall_const, cutoff_spec _ _ _ (period_pos n)]
  have bi (x q r : ℕ) : (block n x (q * period n + r) : ℝ) ≤ ε * (q * period n + r + 1 : ℕ) ↔
      (block n x r : ℝ) - ε * ((r : ℝ) + 1) ≤ (q : ℝ) * (ε * period n - block n x (period n)) := by
    rw [block_period_decomp]; push_cast; constructor <;> intro h <;> nlinarith
  refine ⟨fun h z hz x => ?_, fun h x r q hy => (bi x q r).1 (by simpa [local_eq] using h _ hy x)⟩
  cases z with
  | zero => simp [Erdos450.localCount]
  | succ L =>
    let P := period n
    let x' : Fin P := ⟨x % P, Nat.mod_lt _ (period_pos n)⟩
    let r : Fin P := ⟨L % P, Nat.mod_lt _ (period_pos n)⟩
    have hL : L / P * P + (r : ℕ) = L := by simpa [r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div L P
    have hb := (bi x' (L / P) r).2 (h x' r (L / P) (by change y ≤ L / P * P + (r : ℕ) + 1; omega))
    rw [show L / P * period n + (r : ℕ) = L from hL, (block_periodic n L).map_mod_nat x] at hb
    simpa [Nat.succ_eq_add_one, local_eq] using hb

theorem OMA.solution : Erdos450.erdos_450.answer = OMA.answer →
    type_of% @Erdos450.erdos_450 := by
  intro ha ε _ n
  rw [ha, Erdos450.windowThreshold]
  refine le_antisymm ?_ (le_iInf fun y => (answer_spec ε n y.1).2 y.2)
  cases h : OMA.answer ε n with
  | top => exact le_top
  | coe y => exact iInf_le_of_le ⟨y, (answer_spec ε n y).1 h.le⟩ le_rfl

end
