import FormalConjectures.ErdosProblems.«35»

section
open scoped Pointwise Classical
open Finset Real

private abbrev cR (S : Finset ℕ) : ℝ := #S

private lemma cRm {S T : Finset ℕ} (h : S ⊆ T) : cR S ≤ cR T := Nat.cast_le.2 (card_le_card h)

private lemma cRs {S T : Finset ℕ} (h : S ⊆ T) : cR (T \ S) + cR S = cR T := by
  simpa only [cR, Nat.cast_add] using congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card h)

private def cl (n : ℕ) (Y : Finset ℕ) := {x ∈ Y | x ≤ n}

private lemma mca {n z : ℕ} {Y S : Finset ℕ} : z ∈ cl n (Y + S) ↔ z ≤ n ∧ ∃ y ∈ Y, ∃ s ∈ S, y + s = z := by
  rw [cl, mem_filter, mem_add, and_comm]

private def fr (n c : ℕ) (Y V : Finset ℕ) := {y ∈ Y | y + c ≤ n ∧ y + c ∉ V}

private lemma cci (n c : ℕ) (Y S : Finset ℕ) : cR (cl n (Y + insert c S)) = cR (cl n (Y + S)) + cR (fr n c Y (cl n (Y + S))) := by
  have u : cl n (Y + insert c S) = cl n (Y + {c}) ∪ cl n (Y + S) := by simp only [insert_eq, add_union, cl, filter_union]
  have e V : cl n (Y + {c}) \ V = fr n c Y V + {c} := by ext; simp [fr, cl, mem_add]; aesop
  unfold cR; rw [u, ← card_sdiff_add_card, e, card_add_singleton, Nat.cast_add, add_comm]

private lemma tp {n k : ℕ} {X B : Finset ℕ} {C : ℝ} (hC : 0 < C)
    (htop : ∀ U ⊆ X, C ^ (k + 1) * cR U ≤ cR (cl n (U + (k + 1) • B))) : C * cR X ≤ cR (cl n (X + B)) := by
  by_contra! h
  obtain ⟨Y, hY, hmin⟩ := exists_min_image X.powerset (fun U => cR (cl n (U + B)) - C * cR U) ⟨X, mem_powerset_self _⟩
  have hYX := mem_powerset.1 hY
  have htr S : cR (cl n (Y + B + S)) ≤ C * cR (cl n (Y + S)) := by
    induction S using Finset.induction_on with
    | empty => simp [cl, cR]
    | insert c S _ ih =>
      rw [cci, cci]
      let D := fr n c Y (cl n (Y + S)); let E := fr n c (Y + B) (cl n (Y + B + S))
      have hD : D ⊆ Y := filter_subset _ _
      have hE : E ⊆ cl n (Y + B) := fun z hz => by obtain ⟨hz, hn, _⟩ := mem_filter.1 hz; exact mem_filter.2 ⟨hz, by omega⟩
      have blk : cl n ((Y \ D) + B) ⊆ cl n (Y + B) \ E := fun z hz => by
        obtain ⟨hzn, x, hx, b, hb, rfl⟩ := mca.1 hz; obtain ⟨hxX, hxD⟩ := mem_sdiff.1 hx
        refine mem_sdiff.2 ⟨mca.2 ⟨hzn, x, hxX, b, hb, rfl⟩, fun hzE => ?_⟩
        obtain ⟨_, hn, hnew⟩ := mem_filter.1 hzE
        have hO : x + c ∈ cl n (Y + S) := by by_contra h; exact hxD (mem_filter.2 ⟨hxX, by omega, h⟩)
        obtain ⟨_, a, ha, s, hs, he⟩ := mca.1 hO
        exact hnew (mca.2 ⟨hn, a + b, add_mem_add ha hb, s, hs, by omega⟩)
      have := hmin (Y \ D) (mem_powerset.2 (sdiff_subset.trans hYX)); rw [← cRs hD] at this
      linarith [cRm blk, cRs hE]
  have hpow j : cR (cl n (Y + (j + 1) • B)) ≤ C ^ j * cR (cl n (Y + B)) := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul', ← add_assoc, pow_succ', mul_assoc]; exact (htr _).trans (mul_le_mul_of_nonneg_left ih hC.le)
  have := mul_lt_mul_of_pos_left (by linarith [hmin X (mem_powerset_self _)] : cR (cl n (Y + B)) < C * cR Y) (pow_pos hC k)
  have h2 := htop Y hYX; rw [pow_succ'] at h2; linarith [hpow k]

private noncomputable def bp (B : Set ℕ) (n : ℕ) := {x ∈ range (n + 1) | x ∈ B}

private lemma mbn {B : Set ℕ} {n k x : ℕ} (hx : x ∈ k • B) (hxn : x ≤ n) : x ∈ k • bp B n := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    rw [succ_nsmul] at hx ⊢; obtain ⟨d, hd, b, hb, rfl⟩ := Set.mem_add.1 hx
    exact add_mem_add (ih hd (by omega)) (mem_filter.2 ⟨mem_range.2 (by omega), hb⟩)

private noncomputable abbrev ip (A : Set ℕ) (a b : ℕ) := {x ∈ Ioc a b | x ∈ A}

private lemma mip {A : Set ℕ} {a b x : ℕ} : x ∈ ip A a b ↔ a < x ∧ x ≤ b ∧ x ∈ A := by simp [ip, and_assoc]

theorem OMA.solution : type_of% @Erdos35.erdos_35.variants.plunnecke := fun B k _ hB A hA => by
  obtain _ | k := k
  · simpa using hB 1
  have key n : schnirelmannDensity A ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) * n ≤ cR (ip (A + B) 0 n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      let r d := cR (ip A d n) / ((n : ℝ) - d)
      obtain ⟨d, hd, hmax⟩ := exists_max_image (range n) r ⟨0, mem_range.2 hn⟩
      have hl {d : ℕ} (h : d < n) : 0 < (n : ℝ) - d := sub_pos.2 (Nat.cast_lt.2 h)
      have hd := mem_range.1 hd
      have hq : schnirelmannDensity A ≤ r d := (hmax 0 (mem_range.2 hn)).trans'
        ((le_div_iff₀ (hl hn)).2 (by simpa [ip] using schnirelmannDensity_mul_le_card_filter (A := A) (n := n)))
      have hp := hA.trans_le hq
      have hstep := tp (rpow_pos_of_pos (inv_pos.2 hp) _) (X := ip A d n) (n := n) (B := bp B n) fun Z hZ => by
        obtain rfl | hne := Z.eq_empty_or_nonempty
        · simp [cR, cl]
        let m := Z.min' hne; have hm := mip.1 (hZ (min'_mem Z hne))
        have hsub : Z ⊆ ip A (m - 1) n := fun z hz => by
          have := min'_le Z z hz; obtain ⟨_, hzb, hzA⟩ := mip.1 (hZ hz); exact mip.2 ⟨by omega, hzb, hzA⟩
        have hcov : Ioc (m - 1) n ⊆ cl n (Z + (k + 1) • bp B n) := fun y hy => by
          obtain ⟨hdy, hyb⟩ := mem_Ioc.1 hy
          exact mca.2 ⟨hyb, m, min'_mem Z hne, y - m, mbn (hB _) (by omega), by omega⟩
        rw [rpow_inv_natCast_pow (inv_pos.2 hp).le k.add_one_ne_zero, inv_mul_le_iff₀ hp]
        refine ((cRm hsub).trans ((div_le_iff₀ (hl (by omega))).1 (hmax _ (mem_range.2 (by omega))))).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
        simpa only [cR, Nat.card_Ioc, Nat.cast_sub (by omega : m - 1 ≤ n)] using cRm hcov
      have hsub : cl n (ip A d n + bp B n) ⊆ ip (A + B) d n := fun y hy => by
        obtain ⟨hyb, x, hx, z, hz, rfl⟩ := mca.1 hy; obtain ⟨hax, _, hxA⟩ := mip.1 hx
        exact mip.2 ⟨by omega, hyb, Set.add_mem_add hxA (mem_filter.1 hz).2⟩
      have := mul_le_mul_of_nonneg_right (rpow_le_rpow hA.le hq (sub_nonneg.2 (Nat.cast_inv_le_one (k + 1)))) (hl hd).le
      rw [rpow_sub hp, rpow_one, div_eq_inv_mul] at this
      rw [← div_mul_cancel₀ (cR (ip A d n)) (hl hd).ne', inv_rpow hp.le] at hstep
      rw [cR, ip, ← Ioc_union_Ioc_eq_Ioc d.zero_le hd.le, filter_union,
        card_union_of_disjoint (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)), Nat.cast_add (#_)]
      linarith [ih d hd, cRm hsub]
  exact le_schnirelmannDensity_iff.2 fun n hn => (le_div_iff₀ (by simpa)).2 (key n)

end
