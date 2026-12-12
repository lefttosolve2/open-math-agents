import OMAStatements.S_mo_40439

/-!
Exact smooth sampling by splitting the rank interval at a prime.
Dividing out a prescribed factor also gives the full joint valuation law.
-/

open OMA.S_mo_40439

namespace SmoothRanks

lemma in_box {P : Finset ℕ} {l h n : ℕ} :
    n ∈ box P l h ↔ (l < n ∧ n ≤ h) ∧ n.primeFactors ⊆ P := by
  simp only [box, Finset.mem_filter, Finset.mem_Ioc]

lemma scale {P : Finset ℕ} {d : ℕ} (hd : 0 < d) (hs : d.primeFactors ⊆ P)
    (l h m : ℕ) :
    d * m ∈ box P l h ↔ m ∈ box P (l / d) (h / d) := by
  rw [in_box, in_box, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, Nat.mul_comm m d]
  by_cases hm : m = 0
  · simp [hm]
  rw [Nat.primeFactors_mul hd.ne' hm, Finset.union_subset_iff]
  simp only [hs, true_and]

lemma partition {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hP : p ∈ P) (l h : ℕ) :
    let A := box (P.erase p) l h
    let B := (box P (l / p) (h / p)).image (fun x => p * x)
    box P l h = A ∪ B ∧ Disjoint A B := by
  have sub : p.primeFactors ⊆ P := by simpa only [hp.primeFactors, Finset.singleton_subset_iff]
  have avoids : ∀ n ∈ box (P.erase p) l h, ¬ p ∣ n := by
    intro n hn hd
    obtain ⟨⟨hl, _⟩, hs⟩ := in_box.mp hn
    exact Finset.notMem_erase p P (hs (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
  constructor
  · ext n
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hn
      by_cases hd : p ∣ n
      · obtain ⟨m, rfl⟩ := hd
        exact Or.inr ⟨m, (scale hp.pos sub l h m).mp hn, rfl⟩
      · obtain ⟨hb, hs⟩ := in_box.mp hn
        refine Or.inl (in_box.mpr ⟨hb, ?_⟩)
        intro q hq
        refine Finset.mem_erase.mpr ⟨?_, hs hq⟩
        intro eq
        subst q
        exact hd (Nat.mem_primeFactors.mp hq).2.1
    · rintro (hn | ⟨m, hm, rfl⟩)
      · obtain ⟨hb, hs⟩ := in_box.mp hn
        exact in_box.mpr ⟨hb, fun _ hq => (Finset.mem_erase.mp (hs hq)).2⟩
      · exact (scale hp.pos sub l h m).mpr hm
  · apply Finset.disjoint_left.mpr
    intro n hn hb
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hb
    exact avoids _ hn (dvd_mul_right p m)

lemma ranks (a c p : ℕ) (f g : ℕ → ℕ) :
    (Finset.range (a + c)).image (fun i => if i < a then f i else p * g (i - a)) =
    (Finset.range a).image f ∪ ((Finset.range c).image g).image (fun x => p * x) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < a
    · exact Or.inl ⟨i, h, (if_pos h).symm⟩
    · exact Or.inr ⟨g (i - a), ⟨i - a, by omega, rfl⟩, (if_neg h).symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨i, by omega, if_pos hi⟩
    · refine ⟨a + i, by omega, ?_⟩
      rw [if_neg (by omega : ¬ a + i < a), Nat.add_sub_cancel_left]

lemma correct (r : ℕ) : ∀ (P : Finset ℕ) (l h b : ℕ),
    (∀ p ∈ P, Nat.Prime p) → h < 2 ^ b → P.card + b < r →
    (table r P l h).1 = (box P l h).card ∧
    (Finset.range (table r P l h).1).image (table r P l h).2 = box P l h := by
  induction r with
  | zero =>
    intro P l h b hp hb hr
    omega
  | succ r ih =>
    intro P l h b hp hb hr
    rw [table]
    by_cases hz : h = 0
    · have he : box P l h = ∅ := by
        ext n
        simp only [in_box, Finset.notMem_empty, iff_false]
        omega
      simp [hz, show box P l 0 = ∅ by simpa only [hz] using he]
    rw [if_neg hz]
    by_cases hn : P.Nonempty
    · rw [dif_pos hn]
      let p := P.min' hn
      have pm : p ∈ P := P.min'_mem hn
      have pp := hp p pm
      have ca := Finset.card_pos.mpr hn
      obtain ⟨ac, ai⟩ := ih (P.erase p) l h b
        (fun q hq => hp q (Finset.mem_erase.mp hq).2) hb
        (by rw [Finset.card_erase_of_mem pm]; omega)
      cases b with
      | zero => simp only [pow_zero] at hb; omega
      | succ b =>
        have hb' : h / p < 2 ^ b := by
          rw [Nat.div_lt_iff_lt_mul pp.pos]
          rw [Nat.pow_succ] at hb
          exact lt_of_lt_of_le hb (Nat.mul_le_mul_left _ pp.two_le)
        obtain ⟨cc, ci⟩ := ih P (l / p) (h / p) b hp hb' (by omega)
        obtain ⟨he, hd⟩ := partition pp pm l h
        let A := table r (P.erase p) l h
        let C := table r P (l / p) (h / p)
        change A.1 + C.1 = (box P l h).card ∧
          (Finset.range (A.1 + C.1)).image
            (fun i => if i < A.1 then A.2 i else p * C.2 (i - A.1)) = box P l h
        constructor
        · rw [he, Finset.card_union_of_disjoint hd,
            Finset.card_image_of_injective _ (fun _ _ eq => Nat.mul_left_cancel pp.pos eq)]
          exact congrArg₂ Nat.add ac cc
        · rw [ranks]
          exact (congrArg₂ (fun s t : Finset ℕ => s ∪ t.image (fun x => p * x)) ai ci).trans he.symm
    · rw [dif_neg hn]
      have hP := Finset.not_nonempty_iff_eq_empty.mp hn
      have e : ∀ n, n ∈ box P l h ↔ (l < n ∧ n ≤ h) ∧ (n = 0 ∨ n = 1) := by
        intro n
        rw [in_box, hP, Finset.subset_empty, Nat.primeFactors_eq_empty]
      by_cases hl : l = 0
      · have h1 : box P l h = {1} := by
          ext n
          rw [e, Finset.mem_singleton]
          omega
        rw [h1]
        simp [hl]
      · have h0 : box P l h = ∅ := by
          ext n
          simp only [e, Finset.notMem_empty, iff_false]
          omega
        simp [h0, hl]

lemma factor_mem {m p : ℕ} :
    p ∈ m.primeFactors ↔ m.factorization p ≠ 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]

/-- Prescribing the T-part d leaves precisely the cofactors supported outside T. -/
lemma fiber (P T : Finset ℕ) (l h d : ℕ) (hT : T ⊆ P) (hd : 0 < d)
    (hs : d.primeFactors ⊆ T) :
    (box P l h).filter (fun n => ∀ p ∈ T, n.factorization p = d.factorization p) =
      (box (P \ T) (l / d) (h / d)).image (fun m => d * m) := by
  have sc := scale hd (Finset.Subset.trans hs hT) l h
  ext n
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hn, hv⟩
    have hn' : n ≠ 0 := (Nat.lt_of_le_of_lt (Nat.zero_le l) (in_box.mp hn).1.1).ne'
    have dvd : d ∣ n := by
      apply (Nat.factorization_le_iff_dvd hd.ne' hn').mp
      intro p
      by_cases hq : p ∈ d.primeFactors
      · exact le_of_eq (hv p (hs hq)).symm
      · rw [not_iff_not.mpr factor_mem] at hq
        rw [not_not.mp hq]
        exact Nat.zero_le _
    obtain ⟨m, rfl⟩ := dvd
    obtain ⟨hb, hm⟩ := in_box.mp ((sc m).mp hn)
    have hm' : m ≠ 0 := (Nat.lt_of_le_of_lt (Nat.zero_le _) hb.1).ne'
    refine ⟨m, in_box.mpr ⟨hb, ?_⟩, rfl⟩
    intro q hq
    refine Finset.mem_sdiff.mpr ⟨hm hq, ?_⟩
    intro ht
    have eq := hv q ht
    rw [Nat.factorization_mul hd.ne' hm', Finsupp.add_apply] at eq
    exact (factor_mem.mp hq) (by omega)
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hb, hsub⟩ := in_box.mp hm
    have hm' : m ≠ 0 := (Nat.lt_of_le_of_lt (Nat.zero_le _) hb.1).ne'
    refine ⟨(sc m).mpr (in_box.mpr ⟨hb, fun _ hq => (Finset.mem_sdiff.mp (hsub hq)).1⟩), ?_⟩
    intro q hq
    have z : m.factorization q = 0 := by
      by_contra hne
      exact (Finset.mem_sdiff.mp (hsub (factor_mem.mpr hne))).2 hq
    rw [Nat.factorization_mul hd.ne' hm', Finsupp.add_apply, z, Nat.add_zero]

end SmoothRanks

open SmoothRanks

theorem OMA.solution : type_of% @OMA.S_mo_40439.main := by
  intro b S hb hS
  let P := primes S
  let l := 2 ^ (b - 1) - 1
  let h := 2 ^ b - 1
  let r := P.card + b + 1
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ hm => (Finset.mem_filter.mp hm).2
  have hpow : 0 < 2 ^ (b - 1) := Nat.pow_pos (by decide)
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show b - 1 < b by omega)
  have hi : h < 2 ^ b := by unfold h; omega
  obtain ⟨hc, he⟩ := correct r P l h b hp hi (Nat.lt_succ_self _)
  have ht : 2 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have ha : 2 ^ (b - 1) ∈ box P l h := by
    refine in_box.mpr ⟨⟨by unfold l; omega, by unfold h; omega⟩, ?_⟩
    intro q hq
    have hq' := Nat.mem_primeFactors.mp hq
    have h2 := hq'.1.dvd_of_dvd_pow hq'.2.1
    exact (show (2 : ℕ).primeFactors ⊆ P by
      simpa only [Nat.prime_two.primeFactors, Finset.singleton_subset_iff]) (Nat.mem_primeFactors.mpr
        ⟨hq'.1, h2, by decide⟩)
  refine ⟨hc.symm ▸ Finset.card_pos.mpr ⟨_, ha⟩, hc, he, ?_, ?_⟩
  · apply Finset.card_image_iff.mp
    rw [he, Finset.card_range, hc]
  · intro T hT d hd hs
    have sub : P \ T ⊆ P := fun _ hq => (Finset.mem_sdiff.mp hq).1
    have ca := Finset.card_le_card sub
    have hv := correct r (P \ T) (l / d) (h / d) b (fun _ hq => hp _ (sub hq))
      (lt_of_le_of_lt (Nat.div_le_self h d) hi) (by unfold r; omega)
    rw [fiber P T l h d hT hd hs,
      Finset.card_image_of_injective _ (fun _ _ eq => Nat.mul_left_cancel hd eq)]
    exact hv.1.symm
