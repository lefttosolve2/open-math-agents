import OMAStatements.S_mo_257555

section
open Finset Polynomial OMA.S_mo_257555
open scoped BigOperators

private def isP {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) (d : ℕ) : Prop :=
  ∀ i : Fin m, w ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩ = w i

private lemma isP_self {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) : isP hm w m := fun i =>
  congrArg w (Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]))

private lemma isP_mul {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) {d : ℕ} (hd : isP hm w d) (q : ℕ) :
    isP hm w (q * d) := by
  induction q with
  | zero => intro i; exact congrArg w (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))
  | succ q ih =>
    intro i
    have h1 : (i.val + (q + 1) * d) % m = ((i.val + q * d) % m + d) % m := by rw [Nat.add_mul, one_mul, ← add_assoc, Nat.mod_add_mod]
    exact (congrArg w (Fin.ext h1)).trans ((hd ⟨(i.val + q * d) % m, Nat.mod_lt _ hm⟩).trans (ih i))

private lemma isP_mod_eq {A : Type*} {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hdvd : d ∣ m) (w : Fin m → A)
    (hper : isP hm w d) (i : Fin m) : w ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hm hdvd)⟩ = w i := by
  have h := isP_mul hm w hper (i.val / d) ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hm hdvd)⟩
  have heq : (i.val % d + i.val / d * d) % m = i.val := by rw [add_comm, mul_comm, Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  have h' : (⟨(i.val % d + i.val / d * d) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext heq
  rw [h'] at h; exact h.symm

private noncomputable def minP {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) : ℕ := by
  classical exact Nat.find (⟨m, hm, isP_self hm w⟩ : ∃ d, 0 < d ∧ isP hm w d)

private lemma minP_pos {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) : 0 < minP hm w := by
  classical exact (Nat.find_spec (⟨m, hm, isP_self hm w⟩ : ∃ d, 0 < d ∧ isP hm w d)).1

private lemma minP_isP {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) : isP hm w (minP hm w) := by
  classical exact (Nat.find_spec (⟨m, hm, isP_self hm w⟩ : ∃ d, 0 < d ∧ isP hm w d)).2

private lemma minP_le {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) {d : ℕ} (hd0 : 0 < d) (hd : isP hm w d) : minP hm w ≤ d := by
  classical exact Nat.find_min' (⟨m, hm, isP_self hm w⟩ : ∃ d, 0 < d ∧ isP hm w d) ⟨hd0, hd⟩

private lemma minP_dvd {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) : minP hm w ∣ m := by
  rw [Nat.dvd_iff_mod_eq_zero]; by_contra hne
  have hper : isP hm w (m % minP hm w) := fun i => by
    have hq := isP_mul hm w (minP_isP hm w) (m / minP hm w) ⟨(i.val + m % minP hm w) % m, Nat.mod_lt _ hm⟩
    have h1 : (i.val + m % minP hm w + m / minP hm w * minP hm w) % m = i.val := by
      rw [show i.val + m % minP hm w + m / minP hm w * minP hm w = i.val + m by
        rw [add_assoc, add_comm (m % _), mul_comm (m / _), Nat.div_add_mod], Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have h2 : ((i.val + m % minP hm w) % m + m / minP hm w * minP hm w) % m = (i.val + m % minP hm w + m / minP hm w * minP hm w) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1' : (⟨((i.val + m % minP hm w) % m + m / minP hm w * minP hm w) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext (h2.trans h1)
    exact hq.symm.trans (congrArg w h1')
  have := minP_le hm w (Nat.pos_of_ne_zero hne) hper; have := Nat.mod_lt m (minP_pos hm w); omega

private lemma sum_div_prim (k m : ℕ) (hm : 0 < m) : ∑ d ∈ m.divisors, primitiveWords k (d - 1) = (k * k) ^ m := by
  classical
  have hcard : (univ : Finset (Fin m → Fin k × Fin k)).card = (k * k) ^ m := by simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard, show (univ : Finset (Fin m → Fin k × Fin k)).card =
      ∑ d ∈ m.divisors, (univ.filter fun w : Fin m → Fin k × Fin k => minP hm w = d).card by
    rw [← card_biUnion fun d1 _ d2 _ hne => disjoint_left.2 fun w h1 h2 => by simp at h1 h2; exact hne (h1.symm.trans h2)]
    congr 1; ext w; simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    exact ⟨minP hm w, Nat.mem_divisors.2 ⟨minP_dvd hm w, hm.ne'⟩, rfl⟩]
  refine sum_congr rfl fun d hd => ?_
  have hdvd := (Nat.mem_divisors.1 hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdvd hm
  cases d with
  | zero => omega
  | succ d' =>
    simp only [Nat.add_sub_cancel]; unfold primitiveWords
    symm
    refine card_bij (fun (w : Fin m → Fin k × Fin k) _ => fun i : Fin (d' + 1) => w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_dvd hm hdvd)⟩) ?_ ?_ ?_
    · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
      intro s hs0; by_contra hall; push Not at hall
      have hspos : 0 < s.val := Nat.pos_of_ne_zero fun h0 => hs0 (Fin.ext h0)
      have hpd : isP hm w (d' + 1) := hw ▸ minP_isP hm w
      have hps : isP hm w s.val := fun i => by
        let r : Fin (d' + 1) := ⟨i.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
        have h1 := isP_mod_eq hm (Nat.succ_pos d') hdvd w hpd i
        have h2 := isP_mod_eq hm (Nat.succ_pos d') hdvd w hpd ⟨(i.val + s.val) % m, Nat.mod_lt _ hm⟩
        have hf : (⟨((i.val + s.val) % m) % (d' + 1), lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos d')) (Nat.le_of_dvd hm hdvd)⟩ : Fin m) =
            ⟨(r + s).val, lt_of_lt_of_le (r + s).isLt (Nat.le_of_dvd hm hdvd)⟩ :=
          Fin.ext (by dsimp only; rw [Nat.mod_mod_of_dvd _ hdvd, ← Nat.mod_add_mod]; rfl)
        rw [← h2, hf, hall r, h1]
      have := minP_le hm w hspos hps; have := s.isLt; omega
    · intro w1 hw1 w2 hw2 heq; simp only [mem_filter, mem_univ, true_and] at hw1 hw2; funext i
      rw [← isP_mod_eq hm (by omega : 0 < d' + 1) hdvd w1 (hw1 ▸ minP_isP hm w1) i,
        ← isP_mod_eq hm (by omega : 0 < d' + 1) hdvd w2 (hw2 ▸ minP_isP hm w2) i]
      exact congrFun heq ⟨i.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu
      let w : Fin m → Fin k × Fin k := fun i => u ⟨i.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
      refine ⟨w, mem_filter.2 ⟨mem_univ _, ?_⟩, funext fun i => congrArg u (Fin.ext (Nat.mod_eq_of_lt i.isLt))⟩
      have hpd : isP hm w (d' + 1) := fun i => congrArg u (Fin.ext (by dsimp only; rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]))
      have hle := minP_le hm w (Nat.succ_pos d') hpd
      by_contra hne
      let s : Fin (d' + 1) := ⟨minP hm w, lt_of_le_of_ne hle hne⟩
      obtain ⟨i, hi⟩ := hu s fun hs => by have h0 : minP hm w = 0 := (by simpa [s] using congrArg Fin.val hs); have := minP_pos hm w; omega
      have hper := minP_isP hm w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_dvd hm hdvd)⟩
      dsimp only [w] at hper
      rw [show (⟨(i.val + minP hm w) % m % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩ : Fin (d' + 1)) = i + s from
        Fin.ext (by dsimp only; rw [Nat.mod_mod_of_dvd _ hdvd]; rfl),
        show (⟨i.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩ : Fin (d' + 1)) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at hper
      exact hi hper

private lemma len_dvd_prim (k j : ℕ) : (j + 1) ∣ primitiveWords k j := by
  classical
  let W := Fin (j + 1) → Fin k × Fin k
  let S : Finset W := univ.filter fun w : W => ∀ s : Fin (j + 1), s ≠ 0 → ∃ i, w (i + s) ≠ w i
  let rot (s : Fin (j + 1)) (w : W) : W := fun i => w (i + s)
  let orb (w : W) : Finset W := univ.image (fun s => rot s w)
  have hrm : ∀ w ∈ S, ∀ s, rot s w ∈ S := fun w hw s => by
    simp only [S, mem_filter, mem_univ, true_and] at hw ⊢; intro t ht; obtain ⟨i, hi⟩ := hw t ht
    refine ⟨i - s, ?_⟩; dsimp only [rot]; rwa [show i - s + t + s = i + t by abel, show i - s + s = i by abel]
  have hoc : ∀ w ∈ S, (orb w).card = j + 1 := fun w hw => by
    simp only [S, mem_filter, mem_univ, true_and] at hw
    rw [card_image_of_injective _ fun s1 s2 heq => by
      by_contra hne; obtain ⟨i, hi⟩ := hw (s1 - s2) (sub_ne_zero.2 hne)
      have hf := congrFun heq (i - s2); dsimp only [rot] at hf
      rw [show i - s2 + s1 = i + (s1 - s2) by abel, show i - s2 + s2 = i by abel] at hf; exact hi hf]; simp
  have hod : ∀ w1 w2 : W, orb w1 = orb w2 ∨ Disjoint (orb w1) (orb w2) := fun w1 w2 => by
    by_cases h : (orb w1 ∩ orb w2).Nonempty
    · left; obtain ⟨u, hu⟩ := h; rw [mem_inter] at hu
      obtain ⟨s1, _, rfl⟩ := mem_image.1 hu.1; obtain ⟨s2, _, hs2⟩ := mem_image.1 hu.2
      ext v; simp only [orb, mem_image, mem_univ, true_and]
      refine ⟨fun ⟨t, ht⟩ => ⟨t - s1 + s2, ht ▸ funext fun i => by
        have hf := congrFun hs2 (i + (t - s1)); dsimp only [rot] at hf ⊢
        rwa [show i + (t - s1) + s2 = i + (t - s1 + s2) by abel, show i + (t - s1) + s1 = i + t by abel] at hf⟩,
      fun ⟨t, ht⟩ => ⟨t - s2 + s1, ht ▸ funext fun i => by
        have hf := congrFun hs2 (i + (t - s2)); dsimp only [rot] at hf ⊢
        rw [show i + (t - s2) + s2 = i + t by abel, show i + (t - s2) + s1 = i + (t - s2 + s1) by abel] at hf; exact hf.symm⟩⟩
    · right; exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)
  have hS : S = (S.image orb).biUnion id := by
    ext w; simp only [mem_biUnion, mem_image, id_eq]
    exact ⟨fun hw => ⟨orb w, ⟨w, hw, rfl⟩, mem_image.2 ⟨0, mem_univ _, funext fun i => by simp [rot]⟩⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hwu⟩ => by obtain ⟨s, _, rfl⟩ := mem_image.1 hwu; exact hrm u hu s⟩
  have hcard : S.card = (S.image orb).card * (j + 1) := by
    conv_lhs => rw [hS]
    rw [card_biUnion fun O1 h1 O2 h2 hne => by
      obtain ⟨w1, _, rfl⟩ := mem_image.1 h1; obtain ⟨w2, _, rfl⟩ := mem_image.1 h2; exact (hod w1 w2).resolve_left hne,
      sum_congr rfl (g := fun _ => j + 1) fun O hO => by obtain ⟨w, hw, rfl⟩ := mem_image.1 hO; exact hoc w hw, sum_const, smul_eq_mul]
  exact ⟨(S.image orb).card, by change S.card = _; rw [hcard, mul_comm]⟩

private lemma ppow_dvd_prim (k p : ℕ) (hk : 0 < k) (hp : p.Prime) (hpk : p ∣ k) :
    ∀ m, 0 < m → p ^ (m.factorization p + k.factorization p) ∣ primitiveWords k (m - 1) := fun m => by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hpm : p ∣ m
    · let m' := m / p; have hmeq : m = p * m' := (Nat.mul_div_cancel' hpm).symm
      have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmeq; omega
      have hm'lt : m' < m := by have := hp.two_le; nlinarith
      have hsub : m'.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' ⟨p, by rw [hmeq, mul_comm]⟩
      have hsp : (k * k) ^ m' + ∑ d ∈ m.divisors \ m'.divisors, primitiveWords k (d - 1) = (k * k) ^ m := by
        rw [← sum_div_prim k m' hm'0, add_comm, sum_sdiff hsub, sum_div_prim k m hm]
      have hmm : m ∈ m.divisors \ m'.divisors := mem_sdiff.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hm.ne'⟩,
        fun h => by have := Nat.le_of_dvd hm'0 (Nat.mem_divisors.1 h).1; omega⟩
      rw [← add_sum_erase _ _ hmm] at hsp
      let a := m.factorization p; let b := k.factorization p
      have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hm.ne').1 hpm
      have hb1 : 1 ≤ b := (hp.dvd_iff_one_le_factorization hk.ne').1 hpk
      have hdm' : p ^ (a + b) ∣ (k * k) ^ m' := by
        have hkk : p ^ (2 * b * m') ∣ (k * k) ^ m' := by
          rw [pow_mul]; exact pow_dvd_pow_of_dvd (by rw [two_mul, pow_add]; exact mul_dvd_mul (Nat.ordProj_dvd k p) (Nat.ordProj_dvd k p)) m'
        have hpa1 : p ^ (a - 1) ∣ m' := (mul_dvd_mul_iff_left hp.ne_zero).1
          (by rw [← hmeq, ← pow_succ', show a - 1 + 1 = a by omega]; exact Nat.ordProj_dvd m p)
        have h1 := Nat.le_of_dvd hm'0 hpa1; have h2 := Nat.pow_le_pow_left hp.two_le (a - 1)
        have h3 := Nat.lt_two_pow_self (n := a)
        have h4 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
        exact dvd_trans (Nat.pow_dvd_pow p (by nlinarith : a + b ≤ 2 * b * m')) hkk
      have hdr : p ^ (a + b) ∣ ∑ d ∈ (m.divisors \ m'.divisors).erase m, primitiveWords k (d - 1) :=
        dvd_sum fun d hd => by
          have hdne := (mem_erase.1 hd).1; have hds := (mem_erase.1 hd).2
          have hdm := (Nat.mem_divisors.1 (mem_sdiff.1 hds).1).1; have hd0 := Nat.pos_of_dvd_of_pos hdm hm
          have hdf : d.factorization p = a := by
            have hle := (Nat.factorization_le_iff_dvd hd0.ne' hm.ne').2 hdm p
            by_contra hne; apply (mem_sdiff.1 hds).2; refine Nat.mem_divisors.2 ⟨?_, hm'0.ne'⟩
            rw [← Nat.factorization_le_iff_dvd hd0.ne' hm'0.ne']; intro q
            have hmf : m.factorization q = p.factorization q + m'.factorization q := by rw [hmeq, Nat.factorization_mul hp.ne_zero hm'0.ne']; rfl
            have hdq := (Nat.factorization_le_iff_dvd hd0.ne' hm.ne').2 hdm q
            by_cases hq : q = p
            · subst hq; rw [hp.factorization_self] at hmf; change d.factorization q ≤ m'.factorization q; dsimp only [a] at *; omega
            · rw [hp.factorization, Finsupp.single_eq_of_ne hq, zero_add] at hmf; omega
          have := ih d (lt_of_le_of_ne (Nat.le_of_dvd hm hdm) hdne) hd0; rwa [hdf] at this
      exact (Nat.dvd_add_right (dvd_add hdm' hdr)).1 (by rw [show (k * k) ^ m' + (∑ d ∈ (m.divisors \ m'.divisors).erase m, primitiveWords k (d - 1)) +
        primitiveWords k (m - 1) = (k * k) ^ m by linarith]; exact dvd_trans hdm' (Nat.pow_dvd_pow _ hm'lt.le))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]
      have hsm := sum_div_prim k m hm
      rw [← add_sum_erase _ _ (Nat.mem_divisors.2 ⟨dvd_rfl, hm.ne'⟩)] at hsm
      have hdr : p ^ k.factorization p ∣ ∑ d ∈ m.divisors.erase m, primitiveWords k (d - 1) :=
        dvd_sum fun d hd => by
          have hdm := (Nat.mem_divisors.1 (mem_erase.1 hd).2).1; have hd0 := Nat.pos_of_dvd_of_pos hdm hm
          exact dvd_trans (Nat.pow_dvd_pow p (Nat.le_add_left _ _)) (ih d (lt_of_le_of_ne (Nat.le_of_dvd hm hdm) (mem_erase.1 hd).1) hd0)
      exact (Nat.dvd_add_left hdr).1 (hsm.symm ▸ dvd_trans (Nat.ordProj_dvd k p) (dvd_trans (dvd_mul_right k k) (dvd_pow_self _ hm.ne')))

private lemma colors_mul (k j : ℕ) (hk : 0 < k) : colors k j * (j + 1) * k = primitiveWords k j := by
  unfold colors; rw [mul_assoc]; refine Nat.div_mul_cancel ?_
  by_cases h0 : primitiveWords k j = 0
  · rw [h0]; exact dvd_zero _
  · rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.succ_ne_zero j) hk.ne') h0]; intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul (Nat.succ_ne_zero j) hk.ne']
      change (j + 1).factorization p + k.factorization p ≤ (primitiveWords k j).factorization p
      by_cases hpk : p ∣ k
      · have h := ppow_dvd_prim k p hk hp hpk (j + 1) (Nat.succ_pos j); rw [Nat.add_sub_cancel] at h; exact (hp.pow_dvd_iff_le_factorization h0).1 h
      · rw [Nat.factorization_eq_zero_of_not_dvd hpk, add_zero]; exact (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero j) h0).2 (len_dvd_prim k j) p
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

private noncomputable def gP (N m : ℕ) : ℚ[X] := ∑ r ∈ range (N + 1), (X : ℚ[X]) ^ (m * r)
private noncomputable def eP (k N : ℕ) : ℚ[X] := ∏ j ∈ range N, (gP N (j + 1)) ^ colors k j

private lemma eP_coeff (k N n : ℕ) (hn : n ≤ N) : (eP k N).coeff n = (Nat.card (ColoredPartition k n) : ℚ) := by
  classical
  have hp1 : eP k N = ∑ a : (j : Fin N) → Fin (colors k j.val) → Fin (N + 1),
      (X : ℚ[X]) ^ (∑ j : Fin N, (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val) := by
    have h1 : eP k N = ∏ j : Fin N, ∏ _c : Fin (colors k j.val), ∑ r : Fin (N + 1), (X : ℚ[X]) ^ ((j.val + 1) * r.val) := by
      unfold eP gP; rw [← Fin.prod_univ_eq_prod_range]
      exact prod_congr rfl fun j _ => by rw [prod_const, card_univ, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
    rw [h1]; simp_rw [Fintype.prod_sum, prod_pow_eq_pow_sum, mul_sum]
  rw [hp1, finsetSum_coeff]; simp only [coeff_X_pow]
  have hsc : (∑ a : (j : Fin N) → Fin (colors k j.val) → Fin (N + 1),
      if n = ∑ j : Fin N, (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val then (1 : ℚ) else 0) =
      ((univ.filter fun a : (j : Fin N) → Fin (colors k j.val) → Fin (N + 1) =>
        ∑ j : Fin N, (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val = n).card : ℚ) := by
    rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun a _ => by
      by_cases h : ∑ j : Fin N, (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val = n
      · simp [h]
      · simp [h, Ne.symm h]
  rw [hsc]; congr 1; rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hbij (F : Fin N → ℕ) (h0 : ∀ j : Fin N, ¬j.val < n → F j = 0) :
      ∑ j : Fin n, F ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ = ∑ j : Fin N, F j :=
    (sum_bij (fun (j : Fin n) _ => (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin N))
      (fun j _ => mem_filter.2 ⟨mem_univ _, j.isLt⟩) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      (fun j hj => ⟨⟨j.val, (mem_filter.1 hj).2⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)).trans
      (sum_subset (subset_univ _) fun j _ hj => h0 j fun hlt => hj (mem_filter.2 ⟨mem_univ _, hlt⟩))
  refine Nat.card_congr
    { toFun := fun ⟨a, ha⟩ => ⟨fun j c => ⟨(a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c).val, by
        simp only [mem_filter, mem_univ, true_and] at ha
        have h1 := single_le_sum (f := fun c' : Fin (colors k j.val) => (a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c').val) (fun _ _ => Nat.zero_le _) (mem_univ c)
        have h2 := Nat.le_mul_of_pos_left (∑ c' : Fin (colors k j.val), (a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c').val) (Nat.succ_pos j.val)
        have h3 := single_le_sum (f := fun j' : Fin N => (j'.val + 1) * ∑ c' : Fin (colors k j'.val), (a j' c').val) (fun _ _ => Nat.zero_le _) (mem_univ (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin N))
        exact Nat.lt_succ_of_le (h1.trans (h2.trans (h3.trans ha.le)))⟩, by
        simp only [mem_filter, mem_univ, true_and] at ha
        exact (hbij (fun j => (j.val + 1) * ∑ c, (a j c).val) fun j hj => by
          have hle : (j.val + 1) * ∑ c, (a j c).val ≤ n := ha ▸ single_le_sum (f := fun j' : Fin N => (j'.val + 1) * ∑ c', (a j' c').val) (fun _ _ => Nat.zero_le _) (mem_univ j)
          rcases Nat.eq_zero_or_pos (∑ c, (a j c).val) with h0 | hp
          · rw [h0, mul_zero]
          · nlinarith).trans ha⟩
      invFun := fun ⟨b, hb⟩ => ⟨fun j c => if hj : j.val < n then ⟨(b ⟨j.val, hj⟩ c).val, by omega⟩ else ⟨0, Nat.succ_pos N⟩, by
        simp only [mem_filter, mem_univ, true_and]
        rw [← hbij _ fun j hj => by simp [hj]]
        exact (sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun _ _ => by simp [j.isLt])).trans hb⟩
      left_inv := fun ⟨a, ha⟩ => Subtype.ext <| funext fun j => funext fun c => by
        simp only [mem_filter, mem_univ, true_and] at ha
        by_cases hj : j.val < n
        · simp [hj]
        · simp only [dif_neg hj]
          have hle : (j.val + 1) * ∑ c', (a j c').val ≤ n := ha ▸ single_le_sum (f := fun j' : Fin N => (j'.val + 1) * ∑ c', (a j' c').val) (fun _ _ => Nat.zero_le _) (mem_univ j)
          have hs0 : ∑ c', (a j c').val = 0 := by rcases Nat.eq_zero_or_pos (∑ c', (a j c').val) with h0 | hp; exact h0; nlinarith
          have := single_le_sum (f := fun c' : Fin (colors k j.val) => (a j c').val) (fun _ _ => Nat.zero_le _) (mem_univ c)
          exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨b, _⟩ => Subtype.ext <| funext fun j => funext fun c => by simp [j.isLt] }

private def PMod (N : ℕ) (p q : ℚ[X]) : Prop := ∀ i < N, p.coeff i = q.coeff i
private lemma pm_add {N p1 q1 p2 q2} (h1 : PMod N p1 q1) (h2 : PMod N p2 q2) : PMod N (p1 + p2) (q1 + q2) :=
  fun i hi => by rw [coeff_add, coeff_add, h1 i hi, h2 i hi]
private lemma pm_mul {N p1 q1 p2 q2} (h1 : PMod N p1 q1) (h2 : PMod N p2 q2) : PMod N (p1 * p2) (q1 * q2) :=
  fun i hi => by rw [coeff_mul, coeff_mul]; exact sum_congr rfl fun x hx => by have : x.1 + x.2 = i := (by simpa using hx); rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma ode_eP (k N : ℕ) (hk : 0 < k) :
    PMod N ((1 - C ((k : ℚ) ^ 2) * X) * derivative (eP k N)) (C (k : ℚ) * eP k N) := by
  have hg1 (m : ℕ) (hm : 0 < m) : PMod (N + 1) ((1 - (X : ℚ[X]) ^ m) * gP N m) 1 := by
    have ht : ∀ K, (1 - (X : ℚ[X]) ^ m) * ∑ r ∈ range K, (X : ℚ[X]) ^ (m * r) = 1 - (X : ℚ[X]) ^ (m * K) := fun K => by
      induction K with | zero => simp | succ K ih => rw [sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]; ring
    intro i hi; rw [gP, ht (N + 1), coeff_sub, coeff_X_pow, if_neg (by nlinarith), sub_zero]
  have hdg (m : ℕ) (hm : 0 < m) : PMod N (derivative (gP N m)) (gP N m * (C (m : ℚ) * X ^ (m - 1) * gP N m)) := by
    have h1 : PMod N (derivative ((1 - (X : ℚ[X]) ^ m) * gP N m)) 0 := fun i hi => by
      rw [coeff_derivative, hg1 m hm (i + 1) (by omega), coeff_one, if_neg (Nat.succ_ne_zero i), zero_mul, coeff_zero]
    rw [show derivative ((1 - (X : ℚ[X]) ^ m) * gP N m) = (1 - X ^ m) * derivative (gP N m) - C (m : ℚ) * X ^ (m - 1) * gP N m by
      rw [derivative_mul, derivative_sub, derivative_one, derivative_X_pow]; ring] at h1
    have h2 : PMod N ((1 - (X : ℚ[X]) ^ m) * derivative (gP N m)) (C (m : ℚ) * X ^ (m - 1) * gP N m) :=
      fun i hi => sub_eq_zero.1 (by simpa [coeff_sub] using h1 i hi)
    have h3 := pm_mul (fun _ _ => rfl : PMod N (gP N m) _) h2
    have hl : PMod N (gP N m * ((1 - (X : ℚ[X]) ^ m) * derivative (gP N m))) (derivative (gP N m)) := by
      rw [show gP N m * ((1 - (X : ℚ[X]) ^ m) * derivative (gP N m)) = ((1 - X ^ m) * gP N m) * derivative (gP N m) by ring]
      simpa [one_mul] using pm_mul (fun i hi => hg1 m hm i (by omega)) (fun _ _ => rfl : PMod N (derivative (gP N m)) _)
    exact fun i hi => (hl i hi).symm.trans (h3 i hi)
  have hpow {p L : ℚ[X]} (h : PMod N (derivative p) (p * L)) (c : ℕ) : PMod N (derivative (p ^ c)) (p ^ c * (C (c : ℚ) * L)) := by
    induction c with
    | zero => simp [PMod]
    | succ c ih =>
      rw [pow_succ, derivative_mul]
      have hs := pm_add (pm_mul ih (fun _ _ => rfl : PMod N p p)) (pm_mul (fun _ _ => rfl : PMod N (p ^ c) (p ^ c)) h)
      rwa [show p ^ c * (C (c : ℚ) * L) * p + p ^ c * (p * L) = p ^ c * p * (C ((c + 1 : ℕ) : ℚ) * L) by push_cast; rw [map_add, map_one]; ring] at hs
  have hprod (s : Finset ℕ) (p L : ℕ → ℚ[X]) (h : ∀ x ∈ s, PMod N (derivative (p x)) (p x * L x)) :
      PMod N (derivative (∏ x ∈ s, p x)) ((∏ x ∈ s, p x) * ∑ x ∈ s, L x) := by
    classical
    induction s using Finset.induction with
    | empty => simp [PMod]
    | @insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, derivative_mul]
      have hs := pm_add (pm_mul (h a (mem_insert_self a s)) (fun _ _ => rfl : PMod N (∏ x ∈ s, p x) _)) (pm_mul (fun _ _ => rfl : PMod N (p a) _) (ih fun x hx => h x (mem_insert_of_mem hx)))
      rwa [show p a * L a * (∏ x ∈ s, p x) + p a * ((∏ x ∈ s, p x) * ∑ x ∈ s, L x) = p a * (∏ x ∈ s, p x) * (L a + ∑ x ∈ s, L x) by ring] at hs
  let L (j : ℕ) : ℚ[X] := C (colors k j : ℚ) * (C ((j + 1 : ℕ) : ℚ) * X ^ j * gP N (j + 1))
  have hld : PMod N (derivative (eP k N)) (eP k N * (C (k : ℚ) * ∑ t ∈ range N, C ((k : ℚ) ^ 2) ^ t * X ^ t)) := by
    have hp := hprod (range N) (fun j => (gP N (j + 1)) ^ colors k j) L fun j _ => hpow (hdg (j + 1) (Nat.succ_pos j)) (colors k j)
    refine fun t ht => (hp t ht).trans (pm_mul (fun _ _ => rfl : PMod N (eP k N) _) (fun t ht => ?_) t ht)
    rw [finsetSum_coeff]
    have hLc (j : ℕ) : (L j).coeff t = if (j + 1) ∣ (t + 1) then (colors k j : ℚ) * ((j + 1 : ℕ) : ℚ) else 0 := by
      dsimp only [L, gP]; rw [← mul_assoc, ← mul_assoc, ← C_mul, mul_assoc, coeff_C_mul, mul_sum, finsetSum_coeff]
      have ht' : ∑ r ∈ range (N + 1), ((X : ℚ[X]) ^ j * (X : ℚ[X]) ^ ((j + 1) * r)).coeff t =
          ∑ r ∈ range (N + 1), if j + (j + 1) * r = t then (1 : ℚ) else 0 :=
        sum_congr rfl fun r _ => by rw [← pow_add, coeff_X_pow]; split_ifs with h1 h2 <;> first | rfl | omega
      rw [ht']; by_cases hdiv : (j + 1) ∣ (t + 1)
      · rw [if_pos hdiv]; obtain ⟨q, hq⟩ := hdiv
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq
        rw [sum_eq_single (q - 1) (fun r _ hr => if_neg fun heq => by
          have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) (by linarith : (j + 1) * (r + 1) = (j + 1) * q); omega)
          (fun h => absurd (mem_range.2 (by have : q ≤ (j + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos j); omega)) h),
          if_pos (by
            have hqeq : (j + 1) * (q - 1) + (j + 1) = (j + 1) * q := by rw [← Nat.mul_succ, show (q - 1).succ = q by omega]
            omega), mul_one]
      · rw [if_neg hdiv, sum_eq_zero fun r _ => if_neg fun heq => hdiv ⟨r + 1, by linarith⟩, mul_zero]
    rw [sum_congr rfl fun j _ => hLc j, ← sum_filter]
    have hsd : (∑ j ∈ (range N).filter (fun j => (j + 1) ∣ (t + 1)), (colors k j : ℚ) * ((j + 1 : ℕ) : ℚ)) =
        ∑ d ∈ (t + 1).divisors, (colors k (d - 1) : ℚ) * (d : ℚ) :=
      sum_bij (fun j _ => j + 1) (fun j hj => Nat.mem_divisors.2 ⟨(mem_filter.1 hj).2, Nat.succ_ne_zero t⟩)
        (fun _ _ _ _ h => by omega) (fun d hd => by
          have hdvd := (Nat.mem_divisors.1 hd).1; have hd0 := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos t); have hdl := Nat.le_of_dvd (Nat.succ_pos t) hdvd
          exact ⟨d - 1, mem_filter.2 ⟨mem_range.2 (by omega), by rwa [show d - 1 + 1 = d by omega]⟩, by omega⟩) (fun _ _ => by simp)
    rw [hsd, coeff_C_mul, finsetSum_coeff, sum_eq_single t (fun r _ hrt => by rw [← map_pow, coeff_C_mul, coeff_X_pow, if_neg hrt.symm, mul_zero])
      (fun h => absurd (mem_range.2 ht) h), ← map_pow, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    apply mul_right_cancel₀ (Nat.cast_ne_zero.2 hk.ne')
    have hstep : (∑ d ∈ (t + 1).divisors, (colors k (d - 1) : ℚ) * (d : ℚ) * (k : ℚ)) =
        ∑ d ∈ (t + 1).divisors, (primitiveWords k (d - 1) : ℚ) := sum_congr rfl fun d hd => by
      have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hd).1 (Nat.succ_pos t)
      have hm := colors_mul k (d - 1) hk; rw [show d - 1 + 1 = d by omega] at hm
      exact_mod_cast hm
    have hnat : (∑ d ∈ (t + 1).divisors, (primitiveWords k (d - 1) : ℚ)) = ((k * k) ^ (t + 1) : ℚ) := by exact_mod_cast sum_div_prim k (t + 1) (Nat.succ_pos t)
    rw [sum_mul, hstep, hnat]; ring
  have h1 := pm_mul (fun _ _ => rfl : PMod N (1 - C ((k : ℚ) ^ 2) * X) _) hld
  have hgeom : PMod N ((1 - C ((k : ℚ) ^ 2) * X) * ∑ t ∈ range N, C ((k : ℚ) ^ 2) ^ t * X ^ t) 1 := by
    have ht : ∀ K, (1 - C ((k : ℚ) ^ 2) * X) * ∑ t ∈ range K, C ((k : ℚ) ^ 2) ^ t * X ^ t = 1 - (C ((k : ℚ) ^ 2) * X) ^ K := fun K => by
      induction K with | zero => simp | succ K ih => rw [sum_range_succ, mul_add, ih, mul_pow, pow_succ, pow_succ]; ring
    intro i hi; rw [ht N, coeff_sub, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero]
  refine fun i hi => (h1 i hi).trans ?_
  rw [show (1 - C ((k : ℚ) ^ 2) * X) * (eP k N * (C (k : ℚ) * ∑ t ∈ range N, C ((k : ℚ) ^ 2) ^ t * X ^ t)) =
      (C (k : ℚ) * eP k N) * ((1 - C ((k : ℚ) ^ 2) * X) * ∑ t ∈ range N, C ((k : ℚ) ^ 2) ^ t * X ^ t) by ring]
  simpa [mul_one] using pm_mul (fun _ _ => rfl : PMod N (C (k : ℚ) * eP k N) _) hgeom i hi

end

theorem OMA.solution : type_of% @OMA.S_mo_257555.main := fun k n hk => by
  induction n with
  | zero =>
    have : Unique (OMA.S_mo_257555.ColoredPartition k 0) := ⟨⟨fun j => Fin.elim0 j, by simp⟩, fun ⟨_, _⟩ => Subtype.ext (funext fun j => Fin.elim0 j)⟩
    simp [Nat.card_unique]
  | succ m ih =>
    have hode := ode_eP k (m + 1) hk m (Nat.lt_succ_self m)
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hode
    have hX : (Polynomial.X * Polynomial.derivative (eP k (m + 1))).coeff m = (m : ℚ) * (eP k (m + 1)).coeff m := by
      cases m with | zero => simp | succ m' => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
    rw [Polynomial.coeff_derivative, hX, eP_coeff k (m + 1) (m + 1) le_rfl, eP_coeff k (m + 1) m (Nat.le_succ m)] at hode
    have hrec : (m + 1) * Nat.card (OMA.S_mo_257555.ColoredPartition k (m + 1)) = k * (1 + k * m) * Nat.card (OMA.S_mo_257555.ColoredPartition k m) := by
      exact_mod_cast (show ((m + 1 : ℕ) : ℚ) * (Nat.card (OMA.S_mo_257555.ColoredPartition k (m + 1)) : ℚ) =
        (k : ℚ) * (1 + (k : ℚ) * (m : ℚ)) * (Nat.card (OMA.S_mo_257555.ColoredPartition k m) : ℚ) by push_cast at hode ⊢; linarith)
    rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    calc (m + 1) * m.factorial * Nat.card (OMA.S_mo_257555.ColoredPartition k (m + 1))
        = m.factorial * ((m + 1) * Nat.card (OMA.S_mo_257555.ColoredPartition k (m + 1))) := by ring
      _ = (m.factorial * Nat.card (OMA.S_mo_257555.ColoredPartition k m)) * (k * (1 + k * m)) := by rw [hrec]; ring
      _ = k ^ m * k * ((∏ x ∈ Finset.range m, (1 + k * x)) * (1 + k * m)) := by rw [ih]; ring
