import OMAStatements.S_mo_459063

/-!
# Proof of OMA.S_mo_459063.main

Bijective correspondence between multiplicative partitions (unordered factorizations into integers ≥ 2)
of a positive integer `m` and pairs consisting of:
1. a profile assigning to each primitive base `b ≤ m` a total exponent `e b ≤ m` with `∏ b, b ^ e b = m`,
2. an ordinary partition of `e b` for each primitive base `b ≤ m`.
-/

namespace OMA.P_mo_459063

open OMA.S_mo_459063
open scoped Classical

private lemma exists_primBase_pow (d : ℕ) (hd : 2 ≤ d) :
    ∃ b k : ℕ, IsPrimitiveBase b ∧ 1 ≤ k ∧ b ^ k = d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hp : IsPrimitiveBase d
    · exact ⟨d, 1, hp, le_rfl, pow_one d⟩
    · unfold IsPrimitiveBase at hp
      push Not at hp
      obtain ⟨a, j, ha, hj, haj⟩ := hp hd
      have had : a < d := by
        calc
          a = a ^ 1 := (pow_one a).symm
          _ < a ^ j := Nat.pow_lt_pow_right (by omega) (by omega)
          _ = d := haj
      obtain ⟨b, k, hb, hk, hbk⟩ := ih a had ha
      refine ⟨b, k * j, hb, Nat.mul_pos hk (by omega), ?_⟩
      rw [pow_mul, hbk, haj]

private lemma coprime_div_gcd {a b : ℕ} (hg : 0 < Nat.gcd a b) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd a b
  set d := Nat.gcd (a / g) (b / g)
  have hda : g * d ∣ a := by
    calc g * d ∣ g * (a / g) := Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _)
    _ = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hdb : g * d ∣ b := by
    calc g * d ∣ g * (b / g) := Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
    _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hdg : g * d ∣ g := Nat.dvd_gcd hda hdb
  have hd1 : d ∣ 1 := (Nat.mul_dvd_mul_iff_left hg).mp (by simpa only [mul_one] using hdg)
  exact Nat.dvd_one.mp hd1

private lemma pow_eq_one_of_pos {a n : ℕ} (hn : 0 < n) (ha : a ^ n = 1) : a = 1 := by
  by_contra hne
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rw [Nat.zero_pow (by omega)] at ha
    omega
  · have ha2 : 2 ≤ a := by omega
    have hpow2 : 2 ≤ a ^ n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      _ ≤ a ^ n := Nat.pow_le_pow_left ha2 n
    omega

private lemma dvd_of_pow_dvd_pow {n x y : ℕ} (hn : 0 < n) (h : y ^ n ∣ x ^ n) : y ∣ x := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [Nat.zero_pow (by omega), zero_dvd_iff] at h
    have hx : x = 0 := by
      rcases Nat.eq_zero_or_pos x with rfl | hx_pos
      · rfl
      · have : 0 < x ^ n := Nat.pow_pos hx_pos
        omega
    simp [hx]
  · set g := Nat.gcd x y
    have hg : 0 < g := Nat.gcd_pos_of_pos_right x hy
    have hcop : Nat.Coprime (x / g) (y / g) := coprime_div_gcd hg
    have hpow_cop : Nat.Coprime ((x / g) ^ n) ((y / g) ^ n) := hcop.pow n n
    have hx_eq : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hy_eq : g * (y / g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have hdvd' : (y / g) ^ n ∣ (x / g) ^ n := by
      rw [← hy_eq, ← hx_eq, mul_pow, mul_pow] at h
      exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hg)).mp h
    have hd1 : (y / g) ^ n ∣ 1 := by
      rw [Nat.coprime_iff_gcd_eq_one] at hpow_cop
      rw [← hpow_cop]
      exact Nat.dvd_gcd hdvd' (dvd_refl _)
    have hyg1 : y / g = 1 := pow_eq_one_of_pos hn (Nat.dvd_one.mp hd1)
    have hy_eq_g : y = g := by
      rw [← hy_eq, hyg1, mul_one]
    rw [hy_eq_g]
    exact Nat.gcd_dvd_left x y

private lemma exists_common_root_aux (s : ℕ) :
    ∀ c₁ c₂ x y : ℕ, c₁ + c₂ = s → 1 ≤ c₁ → 1 ≤ c₂ → Nat.Coprime c₁ c₂ →
      1 ≤ x → 1 ≤ y → x ^ c₁ = y ^ c₂ → ∃ z : ℕ, x = z ^ c₂ ∧ y = z ^ c₁ := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro c₁ c₂ x y hs hc₁ hc₂ hcop hx hy heq
    have step : ∀ {a b u v : ℕ}, a + b = s → 2 ≤ a → a < b →
        Nat.Coprime a b → 1 ≤ u → 1 ≤ v → u ^ a = v ^ b →
        ∃ z : ℕ, u = z ^ b ∧ v = z ^ a := by
      intro a b u v hsum ha hab hcop_ab hu hv huv
      have hdvd_pow : v ^ a ∣ u ^ a := by
        rw [huv, ← Nat.add_sub_of_le (le_of_lt hab), pow_add]
        exact dvd_mul_right _ _
      have hvu : v ∣ u := dvd_of_pow_dvd_pow (by omega) hdvd_pow
      set q := u / v
      have hq_mul : v * q = u := Nat.mul_div_cancel' hvu
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hu hvu) hv
      have hq_eq : q ^ a = v ^ (b - a) := by
        have hmul : v ^ a * q ^ a = v ^ a * v ^ (b - a) := by
          calc v ^ a * q ^ a = (v * q) ^ a := (mul_pow v q a).symm
          _ = u ^ a := by rw [hq_mul]
          _ = v ^ b := huv
          _ = v ^ (a + (b - a)) := by rw [Nat.add_sub_of_le (le_of_lt hab)]
          _ = v ^ a * v ^ (b - a) := pow_add v a (b - a)
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hv) hmul
      have hcop' : Nat.Coprime a (b - a) := by
        rw [Nat.coprime_iff_gcd_eq_one] at hcop_ab ⊢
        set d := Nat.gcd a (b - a)
        have hda : d ∣ a := Nat.gcd_dvd_left _ _
        have hdb : d ∣ b := by
          rw [← Nat.add_sub_of_le (le_of_lt hab)]
          exact Nat.dvd_add hda (Nat.gcd_dvd_right _ _)
        have hd1 : d ∣ 1 := hcop_ab ▸ Nat.dvd_gcd hda hdb
        exact Nat.dvd_one.mp hd1
      obtain ⟨z, hqz, hvz⟩ := ih (a + (b - a)) (by omega) a (b - a) q v rfl
        (by omega) (by omega) hcop' hq1 hv hq_eq
      refine ⟨z, ?_, hvz⟩
      calc u = v * q := hq_mul.symm
      _ = z ^ a * z ^ (b - a) := by rw [hvz, hqz]
      _ = z ^ (a + (b - a)) := (pow_add z a (b - a)).symm
      _ = z ^ b := by rw [Nat.add_sub_of_le (le_of_lt hab)]
    by_cases hc1_eq : c₁ = 1
    · subst hc1_eq
      exact ⟨y, by simpa using heq, by simp⟩
    · by_cases hc2_eq : c₂ = 1
      · subst hc2_eq
        exact ⟨x, by simp, by simpa using heq.symm⟩
      · have hne : c₁ ≠ c₂ := by
          rintro rfl
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact step hs (by omega) hlt hcop hx hy heq
        · obtain ⟨z, hyz, hxz⟩ := step (by omega) (by omega) hgt hcop.symm hy hx heq.symm
          exact ⟨z, hxz, hyz⟩

private lemma primBase_pow_inj {b₁ k₁ b₂ k₂ : ℕ}
    (hb₁ : IsPrimitiveBase b₁) (hb₂ : IsPrimitiveBase b₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (heq : b₁ ^ k₁ = b₂ ^ k₂) :
    b₁ = b₂ ∧ k₁ = k₂ := by
  set g := Nat.gcd k₁ k₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k₂ (by omega)
  set c₁ := k₁ / g
  set c₂ := k₂ / g
  have hk₁_eq : g * c₁ = k₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ k₂)
  have hk₂_eq : g * c₂ = k₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ k₂)
  have hc₁ : 1 ≤ c₁ := Nat.div_pos (Nat.le_of_dvd hk₁ (Nat.gcd_dvd_left k₁ k₂)) hg
  have hc₂ : 1 ≤ c₂ := Nat.div_pos (Nat.le_of_dvd hk₂ (Nat.gcd_dvd_right k₁ k₂)) hg
  have hcop : Nat.Coprime c₁ c₂ := coprime_div_gcd hg
  have hpow_g : (b₁ ^ c₁) ^ g = (b₂ ^ c₂) ^ g := by
    rw [← pow_mul, ← pow_mul, mul_comm c₁ g, mul_comm c₂ g, hk₁_eq, hk₂_eq, heq]
  have hpow_eq : b₁ ^ c₁ = b₂ ^ c₂ := by
    have h12 : b₁ ^ c₁ ∣ b₂ ^ c₂ := dvd_of_pow_dvd_pow hg (hpow_g ▸ dvd_refl _)
    have h21 : b₂ ^ c₂ ∣ b₁ ^ c₁ := dvd_of_pow_dvd_pow hg (hpow_g ▸ dvd_refl _)
    exact Nat.dvd_antisymm h12 h21
  have hb₁_pos : 1 ≤ b₁ := by have := hb₁.1; omega
  have hb₂_pos : 1 ≤ b₂ := by have := hb₂.1; omega
  obtain ⟨z, hz₁, hz₂⟩ := exists_common_root_aux (c₁ + c₂) c₁ c₂ b₁ b₂ rfl hc₁ hc₂ hcop
    hb₁_pos hb₂_pos hpow_eq
  have hz2 : 2 ≤ z := by
    by_contra hz1'
    have hle1 : z ≤ 1 := by omega
    have hble1 : b₁ ≤ 1 := by
      calc b₁ = z ^ c₂ := hz₁
      _ ≤ 1 ^ c₂ := Nat.pow_le_pow_left hle1 c₂
      _ = 1 := one_pow c₂
    have := hb₁.1
    omega
  have hc2_1 : c₂ = 1 := by
    by_contra hne
    exact hb₁.2 z c₂ hz2 (by omega) hz₁.symm
  have hc1_1 : c₁ = 1 := by
    by_contra hne
    exact hb₂.2 z c₁ hz2 (by omega) hz₂.symm
  refine ⟨?_, ?_⟩
  · calc b₁ = z ^ c₂ := hz₁
    _ = z ^ 1 := by rw [hc2_1]
    _ = z ^ c₁ := by rw [hc1_1]
    _ = b₂ := hz₂.symm
  · calc k₁ = g * c₁ := hk₁_eq.symm
    _ = g * 1 := by rw [hc1_1]
    _ = g * c₂ := by rw [hc2_1]
    _ = k₂ := hk₂_eq

private noncomputable def primBase (d : ℕ) : ℕ :=
  if h : 2 ≤ d then Classical.choose (exists_primBase_pow d h) else 0

private noncomputable def primExp (d : ℕ) : ℕ :=
  if h : 2 ≤ d then Classical.choose (Classical.choose_spec (exists_primBase_pow d h)) else 0

private lemma primBase_spec {d : ℕ} (hd : 2 ≤ d) : IsPrimitiveBase (primBase d) := by
  simp only [primBase, dif_pos hd]
  exact (Classical.choose_spec (Classical.choose_spec (exists_primBase_pow d hd))).1

private lemma primExp_pos {d : ℕ} (hd : 2 ≤ d) : 1 ≤ primExp d := by
  simp only [primExp, dif_pos hd]
  exact (Classical.choose_spec (Classical.choose_spec (exists_primBase_pow d hd))).2.1

private lemma primBase_pow_primExp {d : ℕ} (hd : 2 ≤ d) : primBase d ^ primExp d = d := by
  simp only [primBase, primExp, dif_pos hd]
  exact (Classical.choose_spec (Classical.choose_spec (exists_primBase_pow d hd))).2.2

private lemma primBase_le_self {d : ℕ} (hd : 2 ≤ d) : primBase d ≤ d := by
  calc primBase d = primBase d ^ 1 := (pow_one _).symm
  _ ≤ primBase d ^ primExp d := Nat.pow_le_pow_right (by have := (primBase_spec hd).1; omega) (primExp_pos hd)
  _ = d := primBase_pow_primExp hd

private lemma primBase_pow_eq {b k : ℕ} (hb : IsPrimitiveBase b) (hk : 1 ≤ k) :
    primBase (b ^ k) = b ∧ primExp (b ^ k) = k := by
  have h2 : 2 ≤ b ^ k := by
    calc 2 ≤ b := hb.1
    _ = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ k := Nat.pow_le_pow_right (by have := hb.1; omega) hk
  exact primBase_pow_inj (primBase_spec h2) hb (primExp_pos h2) hk (primBase_pow_primExp h2)

private lemma multiset_map_pow_prod (c : ℕ) (t : Multiset ℕ) :
    (t.map (c ^ ·)).prod = c ^ t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a t ih => simp [ih, pow_add]

private lemma multiset_filter_finset_sum {α ι : Type*} (S : Finset ι)
    (f : ι → Multiset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ S, f i).filter p = ∑ i ∈ S, (f i).filter p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, Multiset.filter_add, ih]

private lemma multiset_map_finset_sum {α β ι : Type*} (S : Finset ι) (f : ι → Multiset α)
    (g : α → β) : (∑ i ∈ S, f i).map g = ∑ i ∈ S, (f i).map g := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, Multiset.map_add, ih]

private lemma multiset_mem_finset_sum {α ι : Type*} (S : Finset ι) (f : ι → Multiset α) {x : α}
    (hx : x ∈ ∑ i ∈ S, f i) : ∃ i ∈ S, x ∈ f i := by
  induction S using Finset.induction_on with
  | empty => simp at hx
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact ⟨a, Finset.mem_insert_self a S, hx⟩
    · obtain ⟨i, hi, hxi⟩ := ih hx
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

private lemma multiset_prod_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ S, f i).prod = ∏ i ∈ S, (f i).prod := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.prod_add, ih]

private lemma multiset_filter_of_forall {α : Type*} (m : Multiset α) (p : α → Prop)
    [DecidablePred p] (hp : ∀ x ∈ m, p x) : m.filter p = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have hpa : p a := hp a (Multiset.mem_cons_self a m)
    have hpm : m.filter p = m := ih (fun x hx => hp x (Multiset.mem_cons_of_mem hx))
    simp [hpa, hpm]

private lemma multiset_filter_of_forall_not {α : Type*} (m : Multiset α) (p : α → Prop)
    [DecidablePred p] (hp : ∀ x ∈ m, ¬ p x) : m.filter p = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have hpa : ¬ p a := hp a (Multiset.mem_cons_self a m)
    have hpm : m.filter p = 0 := ih (fun x hx => hp x (Multiset.mem_cons_of_mem hx))
    simp [hpa, hpm]

private lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | @succ n ih =>
    rw [pow_succ]
    omega

private lemma prod_eq_prod_base_pow (m : ℕ) (s : Multiset ℕ)
    (hs : ∀ d ∈ s, 2 ≤ d ∧ primBase d ≤ m) :
    ∏ b : Base m, b.val.val ^ ((s.filter (fun d => primBase d = b.val.val)).map primExp).sum = s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons d s ih =>
    have hd := hs d (Multiset.mem_cons_self d s)
    have ih' := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    let b₀ : Base m := ⟨⟨primBase d, Nat.lt_succ_of_le hd.2⟩, primBase_spec hd.1⟩
    have h_split :
        ∏ b : Base m, b.val.val ^ (((d ::ₘ s).filter (fun x => primBase x = b.val.val)).map primExp).sum =
          b₀.val.val ^ (((d ::ₘ s).filter (fun x => primBase x = b₀.val.val)).map primExp).sum *
            ∏ b ∈ Finset.univ.erase b₀,
              b.val.val ^ (((d ::ₘ s).filter (fun x => primBase x = b.val.val)).map primExp).sum :=
      (Finset.mul_prod_erase Finset.univ
        (fun b : Base m => b.val.val ^ (((d ::ₘ s).filter (fun x => primBase x = b.val.val)).map primExp).sum)
        (Finset.mem_univ b₀)).symm
    have h_b0 :
        b₀.val.val ^ (((d ::ₘ s).filter (fun x => primBase x = b₀.val.val)).map primExp).sum =
          d * b₀.val.val ^ ((s.filter (fun x => primBase x = b₀.val.val)).map primExp).sum := by
      have hp0 : primBase d = b₀.val.val := rfl
      rw [Multiset.filter_cons, if_pos hp0, Multiset.map_add, Multiset.map_singleton,
        Multiset.sum_add, Multiset.sum_singleton, pow_add]
      rw [show b₀.val.val ^ primExp d = d from primBase_pow_primExp hd.1]
    have h_rest :
        ∏ b ∈ Finset.univ.erase b₀,
          b.val.val ^ (((d ::ₘ s).filter (fun x => primBase x = b.val.val)).map primExp).sum =
          ∏ b ∈ Finset.univ.erase b₀,
            b.val.val ^ ((s.filter (fun x => primBase x = b.val.val)).map primExp).sum := by
      refine Finset.prod_congr rfl fun b hb => ?_
      have hne : b ≠ b₀ := Finset.ne_of_mem_erase hb
      have hne_val : primBase d ≠ b.val.val := by
        intro heq
        apply hne
        exact Subtype.ext (Fin.ext heq.symm)
      rw [Multiset.filter_cons, if_neg hne_val, zero_add]
    have h_fold :
        b₀.val.val ^ ((s.filter (fun x => primBase x = b₀.val.val)).map primExp).sum *
          ∏ b ∈ Finset.univ.erase b₀,
            b.val.val ^ ((s.filter (fun x => primBase x = b.val.val)).map primExp).sum =
          ∏ b : Base m, b.val.val ^ ((s.filter (fun x => primBase x = b.val.val)).map primExp).sum :=
      Finset.mul_prod_erase Finset.univ
        (fun b : Base m => b.val.val ^ ((s.filter (fun x => primBase x = b.val.val)).map primExp).sum)
        (Finset.mem_univ b₀)
    rw [h_split, h_b0, h_rest, mul_assoc, h_fold, ih', Multiset.prod_cons]

private lemma sum_filter_base_eq (m : ℕ) (s : Multiset ℕ)
    (hs : ∀ d ∈ s, 2 ≤ d ∧ primBase d ≤ m) :
    ∑ b : Base m, s.filter (fun d => primBase d = b.val.val) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons d s ih =>
    have hd := hs d (Multiset.mem_cons_self d s)
    have ih' := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    let b₀ : Base m := ⟨⟨primBase d, Nat.lt_succ_of_le hd.2⟩, primBase_spec hd.1⟩
    have h_split :
        ∑ b : Base m, (d ::ₘ s).filter (fun x => primBase x = b.val.val) =
          (d ::ₘ s).filter (fun x => primBase x = b₀.val.val) +
            ∑ b ∈ Finset.univ.erase b₀, (d ::ₘ s).filter (fun x => primBase x = b.val.val) :=
      (Finset.add_sum_erase Finset.univ
        (fun b : Base m => (d ::ₘ s).filter (fun x => primBase x = b.val.val))
        (Finset.mem_univ b₀)).symm
    have h_b0 :
        (d ::ₘ s).filter (fun x => primBase x = b₀.val.val) =
          d ::ₘ s.filter (fun x => primBase x = b₀.val.val) := by
      have hp0 : primBase d = b₀.val.val := rfl
      rw [Multiset.filter_cons, if_pos hp0, Multiset.singleton_add]
    have h_rest :
        ∑ b ∈ Finset.univ.erase b₀, (d ::ₘ s).filter (fun x => primBase x = b.val.val) =
          ∑ b ∈ Finset.univ.erase b₀, s.filter (fun x => primBase x = b.val.val) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b ≠ b₀ := Finset.ne_of_mem_erase hb
      have hne_val : primBase d ≠ b.val.val := by
        intro heq
        apply hne
        exact Subtype.ext (Fin.ext heq.symm)
      rw [Multiset.filter_cons, if_neg hne_val, zero_add]
    have h_fold :
        s.filter (fun x => primBase x = b₀.val.val) +
          ∑ b ∈ Finset.univ.erase b₀, s.filter (fun x => primBase x = b.val.val) =
          ∑ b : Base m, s.filter (fun x => primBase x = b.val.val) :=
      Finset.add_sum_erase Finset.univ
        (fun b : Base m => s.filter (fun x => primBase x = b.val.val))
        (Finset.mem_univ b₀)
    rw [h_split, h_b0, h_rest, Multiset.cons_add, h_fold, ih']

private lemma sigma_partition_ext {m : ℕ} {e₁ e₂ : Profiles m} (he : e₁ = e₂)
    {P₁ : ∀ b : Base m, Nat.Partition (e₁.val b).val}
    {P₂ : ∀ b : Base m, Nat.Partition (e₂.val b).val}
    (hp : ∀ b : Base m, (P₁ b).parts = (P₂ b).parts) :
    (⟨e₁, P₁⟩ : Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) = ⟨e₂, P₂⟩ := by
  subst he
  congr 1
  funext b
  exact Nat.Partition.ext (hp b)

private lemma factorizations_base_le {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) :
    ∀ d ∈ s.val, 2 ≤ d ∧ primBase d ≤ m := by
  intro d hd
  refine ⟨s.prop.1 d hd, ?_⟩
  have hd_dvd : d ∣ m := s.prop.2 ▸ Multiset.dvd_prod hd
  have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd_dvd
  exact le_trans (primBase_le_self (s.prop.1 d hd)) hd_le

private noncomputable def partsAt (m : ℕ) (s : Multiset ℕ) (b : Base m) : Multiset ℕ :=
  (s.filter (fun d => primBase d = b.val.val)).map primExp

private noncomputable def factorizationsTo (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) :
    Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val :=
  let hsb := factorizations_base_le hm s
  have hprod_parts : ∏ b : Base m, b.val.val ^ (partsAt m s.val b).sum = m := by
    dsimp only [partsAt]
    exact (prod_eq_prod_base_pow m s.val hsb).trans s.prop.2
  have hexp_lt : ∀ b : Base m, (partsAt m s.val b).sum < m + 1 := by
    intro b
    have hdvd : b.val.val ^ (partsAt m s.val b).sum ∣ m := by
      conv_rhs => rw [← hprod_parts]
      exact Finset.dvd_prod_of_mem (fun b' : Base m => b'.val.val ^ (partsAt m s.val b').sum)
        (Finset.mem_univ b)
    have hpow_le : b.val.val ^ (partsAt m s.val b).sum ≤ m := Nat.le_of_dvd (by omega) hdvd
    have h2_le : 2 ^ (partsAt m s.val b).sum ≤ b.val.val ^ (partsAt m s.val b).sum :=
      Nat.pow_le_pow_left b.prop.1 _
    have hlt := lt_two_pow (partsAt m s.val b).sum
    omega
  let e : Profiles m :=
    ⟨fun b => ⟨(partsAt m s.val b).sum, hexp_lt b⟩, by simpa using hprod_parts⟩
  let P : ∀ b : Base m, Nat.Partition (e.val b).val := fun b =>
    { parts := partsAt m s.val b
      parts_pos := by
        intro j hj
        simp only [partsAt, Multiset.mem_map, Multiset.mem_filter] at hj
        obtain ⟨d, ⟨hd, _⟩, rfl⟩ := hj
        exact primExp_pos (s.prop.1 d hd)
      parts_sum := rfl }
  ⟨e, P⟩

private noncomputable def factorizationsInv (m : ℕ)
    (ep : Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) : Factorizations m :=
  ⟨∑ b : Base m, (ep.2 b).parts.map (b.val.val ^ ·), by
    refine ⟨?_, ?_⟩
    · intro d hd
      obtain ⟨b, _, hb⟩ := multiset_mem_finset_sum Finset.univ _ hd
      rw [Multiset.mem_map] at hb
      obtain ⟨k, hk, rfl⟩ := hb
      have hk_pos : 0 < k := (ep.2 b).parts_pos hk
      calc 2 ≤ b.val.val := b.prop.1
      _ = b.val.val ^ 1 := (pow_one _).symm
      _ ≤ b.val.val ^ k := Nat.pow_le_pow_right (by have := b.prop.1; omega) hk_pos
    · rw [multiset_prod_finset_sum]
      have hterm : ∀ b : Base m,
          ((ep.2 b).parts.map (b.val.val ^ ·)).prod = b.val.val ^ (ep.1.val b).val := by
        intro b
        rw [multiset_map_pow_prod, (ep.2 b).parts_sum]
      rw [Finset.prod_congr rfl fun b _ => hterm b]
      exact ep.1.prop⟩

private lemma factorizations_left_inv (m : ℕ) (hm : 1 ≤ m) (s : Factorizations m) :
    factorizationsInv m (factorizationsTo m hm s) = s := by
  apply Subtype.ext
  change ∑ b : Base m, (partsAt m s.val b).map (b.val.val ^ ·) = s.val
  have h_inner : ∀ b : Base m,
      (partsAt m s.val b).map (b.val.val ^ ·) =
        s.val.filter (fun d => primBase d = b.val.val) := by
    intro b
    rw [partsAt, Multiset.map_map]
    have hcong : ∀ d ∈ s.val.filter (fun d => primBase d = b.val.val),
        b.val.val ^ primExp d = d := by
      intro d hd
      rw [Multiset.mem_filter] at hd
      rw [← hd.2]
      exact primBase_pow_primExp (s.prop.1 d hd.1)
    calc (s.val.filter (fun d => primBase d = b.val.val)).map (fun d => b.val.val ^ primExp d)
        = (s.val.filter (fun d => primBase d = b.val.val)).map id :=
            Multiset.map_congr rfl hcong
      _ = s.val.filter (fun d => primBase d = b.val.val) := Multiset.map_id _
  rw [Finset.sum_congr rfl fun b _ => h_inner b]
  exact sum_filter_base_eq m s.val (factorizations_base_le hm s)

private lemma factorizations_right_inv (m : ℕ) (hm : 1 ≤ m)
    (ep : Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) :
    factorizationsTo m hm (factorizationsInv m ep) = ep := by
  rcases ep with ⟨e, P⟩
  let s : Multiset ℕ := (factorizationsInv m ⟨e, P⟩).val
  have hs_def : s = ∑ b : Base m, (P b).parts.map (b.val.val ^ ·) := rfl
  have hpart : ∀ b₀ : Base m, partsAt m s b₀ = (P b₀).parts := by
    intro b₀
    rw [partsAt, hs_def, multiset_filter_finset_sum Finset.univ, multiset_map_finset_sum Finset.univ]
    have h_b0 :
        (((P b₀).parts.map (b₀.val.val ^ ·)).filter (fun d => primBase d = b₀.val.val)).map primExp =
          (P b₀).parts := by
      have hfilt :
          ((P b₀).parts.map (b₀.val.val ^ ·)).filter (fun d => primBase d = b₀.val.val) =
            (P b₀).parts.map (b₀.val.val ^ ·) := by
        refine multiset_filter_of_forall _ _ fun d hd => ?_
        rw [Multiset.mem_map] at hd
        obtain ⟨k, hk, rfl⟩ := hd
        exact (primBase_pow_eq b₀.prop ((P b₀).parts_pos hk)).1
      rw [hfilt, Multiset.map_map]
      have hcong : ∀ k ∈ (P b₀).parts, primExp (b₀.val.val ^ k) = k :=
        fun k hk => (primBase_pow_eq b₀.prop ((P b₀).parts_pos hk)).2
      calc (P b₀).parts.map (fun k => primExp (b₀.val.val ^ k))
          = (P b₀).parts.map id := Multiset.map_congr rfl hcong
        _ = (P b₀).parts := Multiset.map_id _
    have h_ne : ∀ b ∈ Finset.univ.erase b₀,
        (((P b).parts.map (b.val.val ^ ·)).filter (fun d => primBase d = b₀.val.val)).map primExp = 0 := by
      intro b hb
      have hne : b ≠ b₀ := Finset.ne_of_mem_erase hb
      have hfilt :
          ((P b).parts.map (b.val.val ^ ·)).filter (fun d => primBase d = b₀.val.val) = 0 := by
        refine multiset_filter_of_forall_not _ _ fun d hd heq => ?_
        rw [Multiset.mem_map] at hd
        obtain ⟨k, hk, rfl⟩ := hd
        rw [(primBase_pow_eq b.prop ((P b).parts_pos hk)).1] at heq
        exact hne (Subtype.ext (Fin.ext heq))
      simp [hfilt]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀), h_b0,
      Finset.sum_eq_zero h_ne, add_zero]
  let ep' := factorizationsTo m hm (factorizationsInv m ⟨e, P⟩)
  change ep' = ⟨e, P⟩
  have hep_eta : ep' = ⟨ep'.1, ep'.2⟩ := rfl
  rw [hep_eta]
  refine sigma_partition_ext ?_ ?_
  · apply Subtype.ext
    funext b₀
    apply Fin.ext
    change (partsAt m s b₀).sum = (e.val b₀).val
    rw [hpart b₀, (P b₀).parts_sum]
  · intro b₀
    change partsAt m s b₀ = (P b₀).parts
    exact hpart b₀

private noncomputable def factorizationsEquiv (m : ℕ) (hm : 1 ≤ m) :
    Factorizations m ≃ Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val where
  toFun := factorizationsTo m hm
  invFun := factorizationsInv m
  left_inv := factorizations_left_inv m hm
  right_inv := factorizations_right_inv m hm

theorem main : ∀ (m : ℕ), 1 ≤ m →
    Nat.card (Factorizations m) =
      ∑ e : Profiles m, ∏ b : Base m, Fintype.card (Nat.Partition (e.val b).val) := by
  intro m hm
  rw [Nat.card_congr (factorizationsEquiv m hm), Nat.card_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]

end OMA.P_mo_459063

theorem OMA.solution : type_of% @OMA.S_mo_459063.main :=
  OMA.P_mo_459063.main
