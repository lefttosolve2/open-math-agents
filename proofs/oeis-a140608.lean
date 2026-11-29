import OMAStatements.S_oeis_a140608
import Mathlib

namespace OMA.A140608Proof

open OMA.S_oeis_a140608

/-- coset leaders mod N -/
abbrev leaders (N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter (fun x => ∀ j < N, x ≤ (2 ^ j * x) % N)

lemma pow_ge (k : ℕ) (hk : 10 ≤ k) : 6 * k * k + 8 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

lemma totient_le_of_three_dvd (N : ℕ) (h3N : 3 ∣ N) : N.totient + N / 3 ≤ N := by
  have hA : N.totient ≤ ((Finset.range N).filter (fun x => ¬ 3 ∣ x)).card := by
    rw [Nat.totient]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨hx.1, fun h3 => ?_⟩
    have h := Nat.dvd_gcd h3N h3
    rw [Nat.Coprime.gcd_eq_one hx.2] at h
    norm_num at h
  have hB : N / 3 ≤ ((Finset.range N).filter (fun x => 3 ∣ x)).card := by
    have hs : ((Finset.range (N / 3)).image (fun t => 3 * t)) ⊆
        (Finset.range N).filter (fun x => 3 ∣ x) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter] at hx ⊢
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨by omega, dvd_mul_right 3 t⟩
    calc N / 3 = ((Finset.range (N / 3)).image (fun t => 3 * t)).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
          simp
      _ ≤ _ := Finset.card_le_card hs
  have hC := Finset.card_filter_add_card_filter_not
    (s := Finset.range N) (fun x => 3 ∣ x)
  simp only [Finset.card_range] at hC
  omega

lemma count_dvd (N c : ℕ) (hN : 0 < N) (hc : 0 < c) :
    ((Finset.Ico 1 N).filter (fun x => N ∣ x * c)).card ≤ c := by
  have hg : 0 < Nat.gcd N c := Nat.gcd_pos_of_pos_left c hN
  have hNd : N = (N / Nat.gcd N c) * Nat.gcd N c :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left N c)).symm
  have hcg : c = (c / Nat.gcd N c) * Nat.gcd N c :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_right N c)).symm
  have hcop : Nat.Coprime (N / Nat.gcd N c) (c / Nat.gcd N c) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hsub : (Finset.Ico 1 N).filter (fun x => N ∣ x * c) ⊆
      (Finset.range (Nat.gcd N c)).image (fun t => (N / Nat.gcd N c) * t) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    have h1 : (N / Nat.gcd N c) ∣ x * (c / Nat.gcd N c) := by
      have h0 : (N / Nat.gcd N c) * Nat.gcd N c ∣ x * (c / Nat.gcd N c) * Nat.gcd N c := by
        rw [← hNd, mul_assoc, ← hcg]; exact hx.2
      exact Nat.dvd_of_mul_dvd_mul_right hg h0
    have h2 : (N / Nat.gcd N c) ∣ x := hcop.dvd_of_dvd_mul_right h1
    obtain ⟨t, ht⟩ := h2
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨t, ?_, ht.symm⟩
    have h3 : (N / Nat.gcd N c) * t < (N / Nat.gcd N c) * Nat.gcd N c := by
      rw [← hNd, ← ht]; exact hx.1.2
    exact Nat.lt_of_mul_lt_mul_left h3
  calc _ ≤ ((Finset.range (Nat.gcd N c)).image (fun t => (N / Nat.gcd N c) * t)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.gcd N c)).card := Finset.card_image_le
    _ = Nat.gcd N c := Finset.card_range _
    _ ≤ c := Nat.le_of_dvd hc (Nat.gcd_dvd_right N c)

lemma cast_eq_of_mod (N a b : ℕ) (h : (a : ZMod N) = (b : ZMod N)) (hb : b < N) :
    a % N = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h, Nat.mod_eq_of_lt hb]

lemma full_bound (N : ℕ) (hN : 1 < N) (o : ℕ) (ho : orderOf (2 : ZMod N) = o) (hoN : o < N)
    (hopos : 0 < o) (F : Finset ℕ) (hF : F ⊆ leaders N)
    (hfull : ∀ x ∈ F, ∀ j, 0 < j → j < o → (2 : ZMod N) ^ j * x ≠ x) :
    F.card * o ≤ N - 1 := by
  have : NeZero N := ⟨by omega⟩
  have h2o : (2 : ZMod N) ^ o = 1 := ho ▸ pow_orderOf_eq_one 2
  have hunit : IsUnit (2 : ZMod N) := IsUnit.of_pow_eq_one h2o hopos.ne'
  have key : ∀ x ∈ F, ∀ y ∈ F, ∀ t, t < N → (2 : ZMod N) ^ t * x = y → x ≤ y := by
    intro x hx y hy t ht hxy
    have hxl := Finset.mem_filter.mp (hF hx)
    have hyl := Finset.mem_filter.mp (hF hy)
    have hyN : y < N := (Finset.mem_Ico.mp hyl.1).2
    have h1 : (2 ^ t * x) % N = y := by
      apply cast_eq_of_mod N _ _ _ hyN
      push_cast; exact hxy
    have := hxl.2 t ht
    omega
  have hmem : ∀ x ∈ F, 1 ≤ x ∧ x < N := fun x hx =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp (hF hx)).1
  calc F.card * o = (F ×ˢ Finset.range o).card := by simp
    _ ≤ (Finset.Ico 1 N).card := by
        apply Finset.card_le_card_of_injOn (fun p => (2 ^ p.2 * p.1) % N)
        · intro a ha
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at ha
          simp only [Finset.coe_Ico, Set.mem_Ico]
          refine ⟨?_, Nat.mod_lt _ (by omega)⟩
          by_contra h0
          push Not at h0
          have h00 : (2 ^ a.2 * a.1) % N = 0 := by omega
          have hz : ((2 ^ a.2 * a.1 : ℕ) : ZMod N) = 0 := by
            rw [← ZMod.natCast_mod, h00]; simp
          push_cast at hz
          have hx0 : ((a.1 : ℕ) : ZMod N) = 0 := (hunit.pow a.2).mul_right_eq_zero.mp hz
          rw [ZMod.natCast_eq_zero_iff] at hx0
          have := hmem a.1 ha.1
          have := Nat.le_of_dvd (by omega) hx0
          omega
        · intro a ha b hb hab
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at ha hb
          simp only at hab
          have hz : (2 : ZMod N) ^ a.2 * (a.1 : ZMod N) = 2 ^ b.2 * (b.1 : ZMod N) := by
            have := congrArg (fun m : ℕ => (m : ZMod N)) hab
            simp only [ZMod.natCast_mod] at this
            push_cast at this
            exact this
          -- move between the two
          have hab' : ∀ (x y i j : ℕ), x ∈ F → y ∈ F → i < o → j < o →
              (2 : ZMod N) ^ i * (x : ZMod N) = 2 ^ j * (y : ZMod N) → x ≤ y := by
            intro x y i j hx hy hi hj hxy
            apply key x hx y hy ((i + (o - j)) % o) (by
              have := Nat.mod_lt (i + (o - j)) hopos; omega)
            rw [← ho, pow_mod_orderOf, ho]
            calc (2 : ZMod N) ^ (i + (o - j)) * x = 2 ^ (o - j) * (2 ^ i * x) := by ring
              _ = 2 ^ (o - j) * (2 ^ j * y) := by rw [hxy]
              _ = 2 ^ (o - j + j) * y := by ring
              _ = y := by rw [Nat.sub_add_cancel hj.le, h2o, one_mul]
          have hxy1 := hab' a.1 b.1 a.2 b.2 ha.1 hb.1 ha.2 hb.2 hz
          have hxy2 := hab' b.1 a.1 b.2 a.2 hb.1 ha.1 hb.2 ha.2 hz.symm
          have he : a.1 = b.1 := le_antisymm hxy1 hxy2
          have hij : a.2 = b.2 := by
            rw [he] at hz
            rcases lt_trichotomy a.2 b.2 with h | h | h
            · exfalso
              apply hfull b.1 hb.1 (b.2 - a.2) (by omega) (by omega)
              have : (2 : ZMod N) ^ a.2 * ((2 : ZMod N) ^ (b.2 - a.2) * b.1) =
                  2 ^ a.2 * b.1 := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le]; exact hz.symm
              exact (hunit.pow a.2).mul_left_cancel this
            · exact h
            · exfalso
              apply hfull b.1 hb.1 (a.2 - b.2) (by omega) (by omega)
              have : (2 : ZMod N) ^ b.2 * ((2 : ZMod N) ^ (a.2 - b.2) * b.1) =
                  2 ^ b.2 * b.1 := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le]; exact hz
              exact (hunit.pow b.2).mul_left_cancel this
          exact Prod.ext he hij
    _ = N - 1 := by simp

lemma iter_two (N : ℕ) (n : ℕ) (z : ZMod N) : (fun w : ZMod N => 2 * w)^[n] z = 2 ^ n * z := by
  induction n with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih]; ring

lemma nonfull_mem (N : ℕ) [NeZero N] (o : ℕ) (ho : orderOf (2 : ZMod N) = o) (x j : ℕ)
    (hj0 : 0 < j) (hjo : j < o) (hx : (2 : ZMod N) ^ j * x = x) :
    ∃ p, 0 < p ∧ 2 * p ≤ o ∧ N ∣ x * (2 ^ p - 1) := by
  have h2o : (2 : ZMod N) ^ o = 1 := ho ▸ pow_orderOf_eq_one 2
  have hpj : Function.IsPeriodicPt (fun w : ZMod N => 2 * w) j (x : ZMod N) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt; rw [iter_two]; exact hx
  have hpo : Function.IsPeriodicPt (fun w : ZMod N => 2 * w) o (x : ZMod N) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt; rw [iter_two, h2o, one_mul]
  have hg := hpj.gcd hpo
  unfold Function.IsPeriodicPt Function.IsFixedPt at hg
  rw [iter_two] at hg
  refine ⟨Nat.gcd j o, Nat.gcd_pos_of_pos_left o hj0, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := Nat.gcd_dvd_right j o
    have hle : Nat.gcd j o ≤ j := Nat.le_of_dvd hj0 (Nat.gcd_dvd_left j o)
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  · rw [← ZMod.natCast_eq_zero_iff]
    have h1 : 1 ≤ 2 ^ Nat.gcd j o := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]
    linear_combination hg

lemma leaders_bound (N e : ℕ) (hN : 1 < N) (he : 0 < e) (heN : e < N)
    (h2e : (2 : ZMod N) ^ e = 1) :
    orderOf (2 : ZMod N) * (leaders N).card ≤ N - 1 + e * ((e / 2) * 2 ^ (e / 2)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hfin : IsOfFinOrder (2 : ZMod N) := isOfFinOrder_iff_pow_eq_one.mpr ⟨e, he, h2e⟩
  have hopos : 0 < orderOf (2 : ZMod N) := hfin.orderOf_pos
  have hoe : orderOf (2 : ZMod N) ≤ e := orderOf_le_of_pow_eq_one he h2e
  have hsplit := Finset.card_filter_add_card_filter_not (s := leaders N)
    (fun x : ℕ => ∀ j, 0 < j → j < orderOf (2 : ZMod N) → (2 : ZMod N) ^ j * (x : ZMod N) ≠ (x : ZMod N))
  have hF := full_bound N hN (orderOf (2 : ZMod N)) rfl (by omega) hopos
    ((leaders N).filter
      (fun x : ℕ => ∀ j, 0 < j → j < orderOf (2 : ZMod N) → (2 : ZMod N) ^ j * (x : ZMod N) ≠ (x : ZMod N)))
    (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2)
  have hG : ((leaders N).filter
      (fun x : ℕ => ¬ ∀ j, 0 < j → j < orderOf (2 : ZMod N) → (2 : ZMod N) ^ j * (x : ZMod N) ≠ (x : ZMod N))).card ≤
      (e / 2) * 2 ^ (e / 2) := by
    have hsub : ((leaders N).filter
        (fun x : ℕ => ¬ ∀ j, 0 < j → j < orderOf (2 : ZMod N) → (2 : ZMod N) ^ j * (x : ZMod N) ≠ (x : ZMod N))) ⊆
        (Finset.Icc 1 (e / 2)).biUnion
          (fun p => (Finset.Ico 1 N).filter (fun x => N ∣ x * (2 ^ p - 1))) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      push Not at hx
      obtain ⟨⟨hxI, -⟩, j, hj0, hjo, hjx⟩ := hx
      obtain ⟨p, hp0, hpo, hdvd⟩ := nonfull_mem N _ rfl x j hj0 hjo hjx
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      exact ⟨p, ⟨hp0, by omega⟩, hxI, hdvd⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Finset.Icc 1 (e / 2),
            ((Finset.Ico 1 N).filter (fun x => N ∣ x * (2 ^ p - 1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Finset.Icc 1 (e / 2), 2 ^ (e / 2) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_Icc] at hp
          have h2p : 2 ≤ 2 ^ p := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.1
          have h3 : 2 ^ p ≤ 2 ^ (e / 2) := Nat.pow_le_pow_right (by norm_num) hp.2
          have := count_dvd N (2 ^ p - 1) (by omega) (by omega)
          omega
      _ = (e / 2) * 2 ^ (e / 2) := by simp
  rw [← hsplit, Nat.mul_add, Nat.mul_comm (orderOf (2 : ZMod N))]
  exact Nat.add_le_add hF (Nat.mul_le_mul hoe hG)

lemma lin1 (k N T B : ℕ) (hN : N + 1 = B) (h : 3 * T ≤ B) (hT : 2 * k + 2 ≤ T) :
    1 < N ∧ 2 * k < N := by omega

lemma lin2 (k N T B A φ X : ℕ) (hT : 2 * k + 2 ≤ T) (hA : 6 * A + 8 * T ≤ B) (hN : N + 1 = B)
    (hphi : φ + N / 3 ≤ N) (hX : X ≤ N - 1 + 2 * A) : (φ + 1 + (X + 1)) / 2 < N := by
  omega

lemma lin3 (a T B : ℕ) (h1 : a + 10 < T) (h2 : T ≤ B) : a < B - 1 := by omega

lemma member (k : ℕ) (hk : 10 ≤ k) :
    Odd (4 ^ k - 1) ∧ 1 < 4 ^ k - 1 ∧ ¬ (4 ^ k - 1).Prime ∧
      A140607 ((4 ^ k - 1 - 1) / 2) < 4 ^ k - 1 := by
  have ht := pow_ge k hk
  have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h4pos : 0 < 4 ^ k := by positivity
  have hkt : 3 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
  have hA : (6 * k * k + 8) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ ht
  have hexp2 : (6 * k * k + 8) * 2 ^ k = 6 * (k * (k * 2 ^ k)) + 8 * 2 ^ k := by ring
  rw [hexp2] at hA
  have hk2 : 2 * k + 2 ≤ 2 ^ k := by nlinarith
  have h2dvd : 2 ∣ 4 ^ k := dvd_pow (by norm_num) (by omega)
  have h3dvd : 3 ∣ 4 ^ k - 1 := by
    have := Nat.sub_dvd_pow_sub_pow 4 1 k
    simpa using this
  set N := 4 ^ k - 1 with hNdef
  have hNB : N + 1 = 2 ^ k * 2 ^ k := by rw [← h4]; omega
  obtain ⟨hN1, hkN⟩ := lin1 k N (2 ^ k) (2 ^ k * 2 ^ k) hNB hkt hk2
  have hodd : N % 2 = 1 := by omega
  refine ⟨Nat.odd_iff.mpr hodd, hN1, ?_, ?_⟩
  · intro hp
    rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
  · have hn : 2 * ((N - 1) / 2) + 1 = N := by omega
    have h2e : (2 : ZMod N) ^ (2 * k) = 1 := by
      have hc : ((4 ^ k : ℕ) : ZMod N) = 1 := by
        have : 4 ^ k = N + 1 := by omega
        rw [this]; push_cast; simp
      rw [pow_mul]; norm_num
      exact_mod_cast hc
    have hb := leaders_bound N (2 * k) hN1 (by omega) hkN h2e
    have hphi := totient_le_of_three_dvd N h3dvd
    rw [show 2 * k / 2 = k by omega] at hb
    have hexp : 2 * k * (k * 2 ^ k) = 2 * (k * (k * 2 ^ k)) := by ring
    rw [hexp] at hb
    have hfin := lin2 k N (2 ^ k) (2 ^ k * 2 ^ k) (k * (k * 2 ^ k)) N.totient _ hk2 hA hNB hphi hb
    unfold A140607 A137576 A006694 A002326 A039649
    rw [hn]
    exact hfin

theorem main_proof : Set.Infinite {m : ℕ | Odd m ∧ 1 < m ∧ ¬ m.Prime ∧
    A140607 ((m - 1) / 2) < m} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨4 ^ (a + 10) - 1, member (a + 10) (by omega), ?_⟩
  have h1 : a + 10 < 2 ^ (a + 10) := Nat.lt_two_pow_self
  have h4 : 4 ^ (a + 10) = 2 ^ (a + 10) * 2 ^ (a + 10) := by rw [← mul_pow]; norm_num
  have h2 : 2 ^ (a + 10) ≤ 2 ^ (a + 10) * 2 ^ (a + 10) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  rw [h4]
  exact lin3 a _ _ h1 h2

end OMA.A140608Proof

open OMA.A140608Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a140608.main := main_proof
