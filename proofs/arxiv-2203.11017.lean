import OMAStatements.S_arxiv_2203_11017

namespace OMA.Arxiv220311017

def IsSingleCycle {α : Type*} (f : Equiv.Perm α) : Prop :=
  ∀ x y : α, ∃ n : ℕ, (f^[n]) x = y

lemma isSingleCycle_of_conj {α β : Type*} (e : α ≃ β)
    (f : Equiv.Perm α) (g : Equiv.Perm β)
    (hconj : ∀ x, g (e x) = e (f x))
    (hf : IsSingleCycle f) : IsSingleCycle g := by
  have hiter : ∀ n x, (g^[n]) (e x) = e ((f^[n]) x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      simp only [Function.iterate_succ_apply', ih, hconj]
  intro x y
  obtain ⟨n, hn⟩ := hf (e.symm x) (e.symm y)
  refine ⟨n, ?_⟩
  have h1 := hiter n (e.symm x)
  rw [Equiv.apply_symm_apply, hn, Equiv.apply_symm_apply] at h1
  exact h1

lemma exists_pos_iterate_eq_self {α : Type*} [Finite α] (f : Equiv.Perm α) (y : α) :
    ∃ p : ℕ, 0 < p ∧ (f^[p]) y = y := by
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (f^[n]) y)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    have h1 : (f^[i]) ((f^[j - i]) y) = (f^[i]) y := by
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      exact hEq.symm
    exact (f.injective.iterate i) h1
  · refine ⟨i - j, by omega, ?_⟩
    have h1 : (f^[j]) ((f^[i - j]) y) = (f^[j]) y := by
      rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
      exact hEq
    exact (f.injective.iterate j) h1

lemma isSingleCycle_of_first_return {α β : Type*} [Finite α]
    (f : Equiv.Perm α) (g : Equiv.Perm β) (emb : β → α)
    (hreach : ∀ x : α, ∃ m : ℕ, ∃ b : β, (f^[m]) x = emb b)
    (hret : ∀ b : β, ∃ k : ℕ, (f^[k]) (emb b) = emb (g b))
    (hg : IsSingleCycle g) : IsSingleCycle f := by
  have hret_iter : ∀ n b, ∃ k : ℕ, (f^[k]) (emb b) = emb ((g^[n]) b) := by
    intro n
    induction n with
    | zero => intro b; exact ⟨0, rfl⟩
    | succ n ih =>
      intro b
      obtain ⟨k1, hk1⟩ := hret b
      obtain ⟨k2, hk2⟩ := ih (g b)
      refine ⟨k2 + k1, ?_⟩
      rw [Function.iterate_add_apply, hk1, hk2, ← Function.iterate_succ_apply]
  have hper_mul : ∀ (p q : ℕ) (y : α), (f^[p]) y = y → (f^[q * p]) y = y := by
    intro p q y hp
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]
  intro x y
  obtain ⟨m1, b1, hb1⟩ := hreach x
  obtain ⟨m2, b2, hb2⟩ := hreach y
  obtain ⟨n, hn⟩ := hg b1 b2
  obtain ⟨k, hk⟩ := hret_iter n b1
  rw [hn] at hk
  obtain ⟨p, hp_pos, hp⟩ := exists_pos_iterate_eq_self f y
  have hm2_le : m2 ≤ m2 * p := Nat.le_mul_of_pos_right m2 hp_pos
  refine ⟨(m2 * p - m2) + k + m1, ?_⟩
  rw [Function.iterate_add_apply, hb1, Function.iterate_add_apply, hk, ← hb2,
      ← Function.iterate_add_apply, show m2 * p - m2 + m2 = m2 * p by omega]
  exact hper_mul p m2 y hp

lemma gcd_mod_right (m n : ℕ) : Nat.gcd m (n % m) = Nat.gcd m n := by
  rw [Nat.gcd_comm, ← Nat.gcd_rec]

lemma gcd_sub_left_of_le {m n : ℕ} (h : n ≤ m) : Nat.gcd (m - n) n = Nat.gcd m n := by
  have h1 := Nat.gcd_add_self_left n (m - n)
  rw [Nat.sub_add_cancel h] at h1
  exact h1.symm

def gammaFn (L d : ℕ) (hd : d < L) (i : Fin L) : Fin L :=
  if h1 : i.val < d then ⟨i.val + 1, by omega⟩
  else if i.val = d then ⟨0, by omega⟩
  else i

def gammaInvFn (L d : ℕ) (hd : d < L) (i : Fin L) : Fin L :=
  if i.val = 0 then ⟨d, hd⟩
  else if i.val ≤ d then ⟨i.val - 1, by omega⟩
  else i

def gammaPerm (L d : ℕ) (hd : d < L) : Equiv.Perm (Fin L) where
  toFun := gammaFn L d hd
  invFun := gammaInvFn L d hd
  left_inv := by
    intro i
    apply Fin.ext
    by_cases h1 : i.val < d
    · have h3 : i.val + 1 ≤ d := by omega
      simp [gammaFn, gammaInvFn, h1, h3]
    · by_cases h2 : i.val = d
      · simp [gammaFn, gammaInvFn, h2]
      · have h3 : ¬ i.val = 0 := by omega
        have h4 : ¬ i.val ≤ d := by omega
        simp [gammaFn, gammaInvFn, h1, h2, h3, h4]
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h1 : i.val = 0
    · simp [gammaFn, gammaInvFn, h1]
    · by_cases h2 : i.val ≤ d
      · have h3 : i.val - 1 < d := by omega
        simp [gammaFn, gammaInvFn, h1, h2, h3]
        omega
      · have h3 : ¬ i.val < d := by omega
        have h4 : ¬ i.val = d := by omega
        simp [gammaFn, gammaInvFn, h1, h2, h3, h4]

def rotPerm (L r : ℕ) (hL : 0 < L) : Equiv.Perm (Fin L) where
  toFun i := ⟨(i.val + r) % L, Nat.mod_lt _ hL⟩
  invFun i := ⟨(i.val + (L - r % L)) % L, Nat.mod_lt _ hL⟩
  left_inv := by
    intro i
    apply Fin.ext
    dsimp only
    have hr : r % L < L := Nat.mod_lt r hL
    have hi : i.val < L := i.isLt
    have h0 : (r + (L - r % L)) % L = 0 := by
      rw [Nat.add_mod]
      by_cases hz : r % L = 0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega : L - r % L < L), show r % L + (L - r % L) = L by omega, Nat.mod_self]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    have hr : r % L < L := Nat.mod_lt r hL
    have hi : i.val < L := i.isLt
    have h0 : ((L - r % L) + r) % L = 0 := by
      rw [Nat.add_comm, Nat.add_mod]
      by_cases hz : r % L = 0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega : L - r % L < L), show r % L + (L - r % L) = L by omega, Nat.mod_self]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]

def phiPerm (L r d : ℕ) (hd : d < L) : Equiv.Perm (Fin L) :=
  (gammaPerm L d hd).trans (rotPerm L r (by omega))

lemma phiPerm_val (L r d : ℕ) (hd : d < L) (i : Fin L) :
    (phiPerm L r d hd i).val =
      ((if i.val < d then i.val + 1 else if i.val = d then 0 else i.val) + r) % L := by
  simp only [phiPerm, Equiv.trans_apply, rotPerm, gammaPerm, gammaFn, Equiv.coe_fn_mk]
  split_ifs <;> rfl

lemma isSingleCycle_phi_congr {L1 L2 r1 r2 d1 d2 : ℕ}
    (hd1 : d1 < L1) (hd2 : d2 < L2)
    (hL : L1 = L2) (hr : r1 % L1 = r2 % L2) (hd : d1 = d2) :
    IsSingleCycle (phiPerm L1 r1 d1 hd1) ↔ IsSingleCycle (phiPerm L2 r2 d2 hd2) := by
  subst hL
  subst hd
  suffices hEq : phiPerm L1 r1 d1 hd1 = phiPerm L1 r2 d1 hd2 by rw [hEq]
  ext i
  rw [phiPerm_val, phiPerm_val]
  rw [Nat.add_mod, hr, ← Nat.add_mod]

lemma phi_zero (L : ℕ) (hL : 0 < L) :
    IsSingleCycle (phiPerm L 0 (L - 1) (by omega)) := by
  have hstep : ∀ i : Fin L, (phiPerm L 0 (L - 1) (by omega) i).val = (i.val + 1) % L := by
    intro i
    rw [phiPerm_val]
    have hi := i.isLt
    by_cases h1 : i.val < L - 1
    · simp only [h1, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt (by omega : i.val + 1 < L)]
    · have h2 : i.val = L - 1 := by omega
      simp [h2, show L - 1 + 1 = L by omega]
  have hiter : ∀ n (i : Fin L),
      ((phiPerm L 0 (L - 1) (by omega))^[n] i).val = (i.val + n) % L := by
    intro n
    induction n with
    | zero =>
      intro i
      simp [Nat.mod_eq_of_lt i.isLt]
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', hstep, ih, Nat.mod_add_mod, Nat.add_assoc]
  intro x y
  refine ⟨L - x.val + y.val, Fin.ext ?_⟩
  rw [hiter]
  have hx := x.isLt
  have hy := y.isLt
  rw [show x.val + (L - x.val + y.val) = L + y.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hy]

def revPerm (L : ℕ) : Equiv.Perm (Fin L) where
  toFun i := ⟨L - 1 - i.val, by omega⟩
  invFun i := ⟨L - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

lemma phi_symm (L r d : ℕ) (hd : d < L) (hr : r < L) :
    IsSingleCycle (phiPerm L r d hd) ↔
      IsSingleCycle (phiPerm L (L - 1 - r) (L - 1 - d) (by omega)) := by
  have hconj : ∀ i : Fin L,
      phiPerm L (L - 1 - r) (L - 1 - d) (by omega) (revPerm L i) =
        revPerm L (phiPerm L r d hd i) := by
    intro i
    apply Fin.ext
    rw [phiPerm_val]
    simp only [revPerm, Equiv.coe_fn_mk]
    rw [phiPerm_val]
    have hi := i.isLt
    by_cases h1 : i.val < d
    · have ha1 : ¬ L - 1 - i.val < L - 1 - d := by omega
      have ha2 : L - 1 - i.val ≠ L - 1 - d := by omega
      simp only [ha1, ha2, h1, ↓reduceIte]
      by_cases hlt : i.val + 1 + r < L
      · rw [Nat.mod_eq_of_lt hlt]
        rw [show L - 1 - i.val + (L - 1 - r) = L + (L - 1 - (i.val + 1 + r)) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (i.val + 1 + r) % L = i.val + 1 + r - L := by
          rw [Nat.mod_eq_sub_mod (by omega : L ≤ i.val + 1 + r), Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show L - 1 - i.val + (L - 1 - r) = L - 1 - (i.val + 1 + r - L) by omega]
        exact Nat.mod_eq_of_lt (by omega)
    · by_cases h2 : i.val = d
      · simp [h2, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega : L - 1 - r < L)]
      · have ha1 : L - 1 - i.val < L - 1 - d := by omega
        simp only [ha1, h1, h2, ↓reduceIte]
        by_cases hlt : i.val + r < L
        · rw [Nat.mod_eq_of_lt hlt]
          rw [show L - 1 - i.val + 1 + (L - 1 - r) = L + (L - 1 - (i.val + r)) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hmod : (i.val + r) % L = i.val + r - L := by
            rw [Nat.mod_eq_sub_mod (by omega : L ≤ i.val + r), Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show L - 1 - i.val + 1 + (L - 1 - r) = L - 1 - (i.val + r - L) by omega]
          exact Nat.mod_eq_of_lt (by omega)
  constructor
  · exact isSingleCycle_of_conj (revPerm L) _ _ hconj
  · intro h2
    refine isSingleCycle_of_conj (revPerm L) _ _ (fun i => ?_) h2
    have h := congrArg (revPerm L) (hconj (revPerm L i))
    have hinv : ∀ x : Fin L, revPerm L (revPerm L x) = x := fun x => Fin.ext (by simp [revPerm]; omega)
    rw [hinv, hinv] at h
    exact h.symm

lemma phi_reduce (L r d : ℕ) (hr0 : 0 < r) (hrL : r < L) (hd : d < L - r) :
    IsSingleCycle (phiPerm (L - r) (r % (L - r)) d hd) →
      IsSingleCycle (phiPerm L r d (by omega)) := by
  intro hg
  set s := L - r with hs_def
  have hs_pos : 0 < s := by omega
  let f := phiPerm L r d (by omega)
  let g := phiPerm s (r % s) d hd
  let emb : Fin s → Fin L := fun i => ⟨i.val, by omega⟩
  have hf_ge : ∀ x : Fin L, s ≤ x.val → (f x).val = x.val - s := by
    intro x hx
    rw [phiPerm_val]
    have hlt : ¬ x.val < d := by omega
    have hne : x.val ≠ d := by omega
    rw [if_neg hlt, if_neg hne]
    have hxL := x.isLt
    rw [Nat.mod_eq_sub_mod (by omega : L ≤ x.val + r)]
    rw [show x.val + r - L = x.val - s by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have hreach : ∀ x : Fin L, ∃ m : ℕ, ∃ b : Fin s, (f^[m]) x = emb b := by
    intro x
    suffices ∀ n : ℕ, ∀ x : Fin L, x.val ≤ n → ∃ m : ℕ, ∃ b : Fin s, (f^[m]) x = emb b from
      this x.val x le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxn
      by_cases hx : x.val < s
      · exact ⟨0, ⟨x.val, hx⟩, Fin.ext rfl⟩
      · have hxge : s ≤ x.val := by omega
        have hfx : (f x).val = x.val - s := hf_ge x hxge
        have hlt : (f x).val < n := by omega
        obtain ⟨m, b, hmb⟩ := ih (f x).val hlt (f x) le_rfl
        exact ⟨m + 1, b, by rw [Function.iterate_succ_apply]; exact hmb⟩
  have hret : ∀ b : Fin s, ∃ k : ℕ, (f^[k]) (emb b) = emb (g b) := by
    intro b
    set g0 := if b.val < d then b.val + 1 else if b.val = d then 0 else b.val with hg0_def
    have hg0_lt : g0 < s := by
      have hb := b.isLt
      simp only [hg0_def]
      split_ifs <;> omega
    have hf1 : (f (emb b)).val = g0 + r := by
      rw [phiPerm_val]
      change (g0 + r) % L = g0 + r
      exact Nat.mod_eq_of_lt (by omega)
    set q := (g0 + r) / s with hq_def
    have hiter : ∀ m ≤ q, ((f^[m + 1]) (emb b)).val = g0 + r - m * s := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.zero_add, Function.iterate_one, Nat.zero_mul, Nat.sub_zero]
        exact hf1
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        rw [Function.iterate_succ_apply']
        have hms : (m + 1) * s ≤ g0 + r := by
          calc (m + 1) * s ≤ q * s := Nat.mul_le_mul_right s hm
            _ ≤ g0 + r := Nat.div_mul_le_self (g0 + r) s
        have hge : s ≤ ((f^[m + 1]) (emb b)).val := by
          rw [ihm]; rw [Nat.succ_mul] at hms; omega
        rw [hf_ge _ hge, ihm, Nat.succ_mul]
        omega
    refine ⟨q + 1, Fin.ext ?_⟩
    rw [hiter q le_rfl]
    change g0 + r - q * s = (g b).val
    rw [phiPerm_val]
    have hmod : g0 + r - q * s = (g0 + r) % s := by
      have hdiv := Nat.div_add_mod (g0 + r) s
      rw [← hq_def, Nat.mul_comm] at hdiv
      omega
    rw [hmod, ← hg0_def]
    rw [Nat.add_mod, Nat.add_mod g0 (r % s), Nat.mod_mod]
  exact isSingleCycle_of_first_return f g emb hreach hret hg

lemma phi_gcd_min (L r : ℕ) (hL : 0 < L) :
    IsSingleCycle (phiPerm L r (Nat.gcd L r - 1) (by
      have := Nat.gcd_le_left r hL
      have := Nat.gcd_pos_of_pos_left r hL
      omega)) := by
  induction L using Nat.strong_induction_on generalizing r with
  | _ L ih =>
    set r' := r % L
    have hr'_lt : r' < L := Nat.mod_lt r hL
    have hgcd_mod : Nat.gcd L r = Nat.gcd L r' := (gcd_mod_right L r).symm
    have hcongr := isSingleCycle_phi_congr
      (L1 := L) (L2 := L) (r1 := r) (r2 := r')
      (d1 := Nat.gcd L r - 1) (d2 := Nat.gcd L r' - 1)
      (by have := Nat.gcd_le_left r hL; have := Nat.gcd_pos_of_pos_left r hL; omega)
      (by have := Nat.gcd_le_left r' hL; have := Nat.gcd_pos_of_pos_left r' hL; omega)
      rfl (Nat.mod_mod r L).symm (by rw [hgcd_mod])
    rw [hcongr]
    by_cases hr0 : r' = 0
    · have hcongr0 := isSingleCycle_phi_congr
        (L1 := L) (L2 := L) (r1 := r') (r2 := 0)
        (d1 := Nat.gcd L r' - 1) (d2 := L - 1)
        (by have := Nat.gcd_le_left r' hL; have := Nat.gcd_pos_of_pos_left r' hL; omega)
        (by omega) rfl (by simp [hr0]) (by simp [hr0])
      rw [hcongr0]
      exact phi_zero L hL
    · have hr'_pos : 0 < r' := Nat.pos_of_ne_zero hr0
      set s := L - r'
      have hs_pos : 0 < s := by omega
      have hs_lt : s < L := by omega
      have hgcd_eq : Nat.gcd L r' = Nat.gcd s (r' % s) := by
        rw [← gcd_sub_left_of_le (le_of_lt hr'_lt), gcd_mod_right]
      have hd_lt : Nat.gcd L r' - 1 < s := by
        have h1 : Nat.gcd s (r' % s) ≤ s := Nat.gcd_le_left _ hs_pos
        have h2 : 0 < Nat.gcd s (r' % s) := Nat.gcd_pos_of_pos_left _ hs_pos
        omega
      refine phi_reduce L r' (Nat.gcd L r' - 1) hr'_pos hr'_lt hd_lt ?_
      have hcongr2 := isSingleCycle_phi_congr
        (L1 := s) (L2 := s) (r1 := r' % s) (r2 := r' % s)
        (d1 := Nat.gcd L r' - 1) (d2 := Nat.gcd s (r' % s) - 1)
        hd_lt (by have := Nat.gcd_le_left (r' % s) hs_pos; have := Nat.gcd_pos_of_pos_left (r' % s) hs_pos; omega)
        rfl rfl (by rw [hgcd_eq])
      rw [hcongr2]
      exact ih s hs_lt (r' % s) hs_pos

lemma phi_gcd_max (L r : ℕ) (hL : 0 < L) :
    IsSingleCycle (phiPerm L r (L - Nat.gcd L (r + 1)) (by
      have := Nat.gcd_pos_of_pos_left (r + 1) hL
      omega)) := by
  set r' := r % L
  have hr'_lt : r' < L := Nat.mod_lt r hL
  have hgcd_mod : Nat.gcd L (r + 1) = Nat.gcd L (r' + 1) := by
    have h1 : (r + 1) % L = (r' + 1) % L := (Nat.mod_add_mod r L 1).symm
    rw [← gcd_mod_right L (r + 1), h1, gcd_mod_right]
  have hcongr := isSingleCycle_phi_congr
    (L1 := L) (L2 := L) (r1 := r) (r2 := r')
    (d1 := L - Nat.gcd L (r + 1)) (d2 := L - Nat.gcd L (r' + 1))
    (by have := Nat.gcd_pos_of_pos_left (r + 1) hL; omega)
    (by have := Nat.gcd_pos_of_pos_left (r' + 1) hL; omega)
    rfl (Nat.mod_mod r L).symm (by rw [hgcd_mod])
  rw [hcongr, phi_symm L r' (L - Nat.gcd L (r' + 1)) _ hr'_lt]
  have hgcd_sub : Nat.gcd L (L - 1 - r') = Nat.gcd L (r' + 1) := by
    have h1 := gcd_sub_left_of_le (show r' + 1 ≤ L by omega)
    have h2 : L - (r' + 1) = L - 1 - r' := by omega
    rw [h2] at h1
    have h3 := gcd_sub_left_of_le (show L - 1 - r' ≤ L by omega)
    have h4 : L - (L - 1 - r') = r' + 1 := by omega
    rw [h4] at h3
    rw [← h3, Nat.gcd_comm, h1]
  have hcongr2 := isSingleCycle_phi_congr
    (L1 := L) (L2 := L) (r1 := L - 1 - r') (r2 := L - 1 - r')
    (d1 := L - 1 - (L - Nat.gcd L (r' + 1))) (d2 := Nat.gcd L (L - 1 - r') - 1)
    (by omega)
    (by have := Nat.gcd_le_left (L - 1 - r') hL; have := Nat.gcd_pos_of_pos_left (L - 1 - r') hL; omega)
    rfl rfl (by
      have := Nat.gcd_le_left (r' + 1) hL
      have := Nat.gcd_pos_of_pos_left (r' + 1) hL
      omega)
  rw [hcongr2]
  exact phi_gcd_min L (L - 1 - r') hL

lemma phi_one_even (L j : ℕ) (hj : 2 * j < L) :
    IsSingleCycle (phiPerm L 1 (2 * j) hj) := by
  induction L using Nat.strong_induction_on generalizing j with
  | _ L ih =>
    by_cases hL1 : L = 1
    · subst hL1
      have hj0 : j = 0 := by omega
      subst hj0
      exact (isSingleCycle_phi_congr (by omega) (by decide) rfl rfl (by decide)).mpr (phi_gcd_min 1 1 (by omega))
    · by_cases hL2 : L = 2
      · subst hL2
        have hj0 : j = 0 := by omega
        subst hj0
        exact (isSingleCycle_phi_congr (by omega) (by decide) rfl rfl (by decide)).mpr (phi_gcd_min 2 1 (by omega))
      · by_cases hlt : 2 * j < L - 1
        · refine phi_reduce L 1 (2 * j) (by omega) (by omega) hlt ?_
          exact (isSingleCycle_phi_congr hlt hlt rfl (Nat.mod_mod 1 (L - 1)) rfl).mpr (ih (L - 1) (by omega) j hlt)
        · have heq : L = 2 * j + 1 := by omega
          have hgcd : Nat.gcd L 2 = 1 := by
            rw [heq, Nat.gcd_comm, ← gcd_mod_right 2 (2 * j + 1)]
            have : (2 * j + 1) % 2 = 1 := by omega
            rw [this]; simp
          have hcongr := isSingleCycle_phi_congr
            (L1 := L) (L2 := L) (r1 := 1) (r2 := 1)
            (d1 := 2 * j) (d2 := L - Nat.gcd L (1 + 1))
            hj (by have := Nat.gcd_pos_of_pos_left (1 + 1) (by omega : 0 < L); omega)
            rfl rfl (by rw [show 1 + 1 = 2 by rfl, hgcd]; omega)
          rw [hcongr]
          exact phi_gcd_max L 1 (by omega)

lemma phi_string (b A R j : ℕ) (hb : 2 ≤ b) (hA : 2 ≤ A)
    (hR1 : 1 ≤ R) (hRA : R < A) (hcop : Nat.Coprime R A) (hj : j ≤ (b - 1) / 2) :
    IsSingleCycle (phiPerm (A * b) (R * b) (b - 1 + 2 * j) (by
      have : 2 * j ≤ b - 1 := by omega
      have : 2 * b ≤ A * b := Nat.mul_le_mul_right b hA
      omega)) := by
  have h2j : 2 * j ≤ b - 1 := by omega
  induction A using Nat.strong_induction_on generalizing R with
  | _ A ih =>
    have hd_lt_2b : b - 1 + 2 * j < 2 * b := by omega
    by_cases hgap : 2 ≤ A - R
    · have hs_eq : A * b - R * b = (A - R) * b := (Nat.sub_mul A R b).symm
      have hd_lt_s : b - 1 + 2 * j < A * b - R * b := by
        rw [hs_eq]
        have : 2 * b ≤ (A - R) * b := Nat.mul_le_mul_right b hgap
        omega
      refine phi_reduce (A * b) (R * b) (b - 1 + 2 * j) (by nlinarith) (by nlinarith) hd_lt_s ?_
      set A' := A - R
      set R' := R % A'
      have hcop' : Nat.Coprime R A' := by
        rw [Nat.Coprime, Nat.gcd_comm, gcd_sub_left_of_le (le_of_lt hRA), Nat.gcd_comm]
        exact hcop
      have hcopR' : Nat.Coprime R' A' := by
        rw [Nat.Coprime, Nat.gcd_comm, gcd_mod_right, Nat.gcd_comm]
        exact hcop'
      have hR'_pos : 1 ≤ R' := by
        by_contra h0
        have hR'0 : R' = 0 := by omega
        rw [hR'0, Nat.coprime_zero_left] at hcopR'
        omega
      have hR'_lt : R' < A' := Nat.mod_lt R (by omega)
      have hmod_mul : (R * b) % (A' * b) = R' * b := Nat.mul_mod_mul_right b R A'
      have hcongr := isSingleCycle_phi_congr
        (L1 := A * b - R * b) (L2 := A' * b)
        (r1 := (R * b) % (A * b - R * b)) (r2 := R' * b)
        (d1 := b - 1 + 2 * j) (d2 := b - 1 + 2 * j)
        hd_lt_s (by have : 2 * b ≤ A' * b := Nat.mul_le_mul_right b hgap; omega)
        hs_eq
        (by rw [hs_eq, hmod_mul])
        rfl
      rw [hcongr]
      exact ih A' (by omega) R' hgap hR'_pos hR'_lt hcopR'
    · have hR_eq : R = A - 1 := by omega
      subst hR_eq
      have hAb : A * b = (A - 1) * b + b := by
        calc A * b = ((A - 1) + 1) * b := by rw [Nat.sub_add_cancel (by omega)]
          _ = (A - 1) * b + b := by rw [Nat.add_mul, one_mul]
      have hA1b : (A - 1) * b = (A - 2) * b + b := by
        calc (A - 1) * b = ((A - 2) + 1) * b := by congr 1; omega
          _ = (A - 2) * b + b := by rw [Nat.add_mul, one_mul]
      have h2j_le_A1b : 2 * j ≤ (A - 1) * b := by omega
      rw [phi_symm (A * b) ((A - 1) * b) (b - 1 + 2 * j) (by omega) (by omega)]
      have hr1 : A * b - 1 - (A - 1) * b = b - 1 := by omega
      have hd1 : A * b - 1 - (b - 1 + 2 * j) = (A - 1) * b - 2 * j := by omega
      have hcongr1 := isSingleCycle_phi_congr
        (L1 := A * b) (L2 := A * b)
        (r1 := A * b - 1 - (A - 1) * b) (r2 := b - 1)
        (d1 := A * b - 1 - (b - 1 + 2 * j)) (d2 := (A - 1) * b - 2 * j)
        (by omega) (by omega) rfl (by rw [hr1]) hd1
      rw [hcongr1]
      have hs1_eq : A * b - (b - 1) = (A - 1) * b + 1 := by omega
      have hd1_lt : (A - 1) * b - 2 * j < A * b - (b - 1) := by omega
      refine phi_reduce (A * b) (b - 1) ((A - 1) * b - 2 * j) (by omega) (by omega) hd1_lt ?_
      have hcongr2 := isSingleCycle_phi_congr
        (L1 := A * b - (b - 1)) (L2 := (A - 1) * b + 1)
        (r1 := (b - 1) % (A * b - (b - 1))) (r2 := b - 1)
        (d1 := (A - 1) * b - 2 * j) (d2 := (A - 1) * b - 2 * j)
        hd1_lt (by omega) hs1_eq
        (by rw [hs1_eq, Nat.mod_mod]) rfl
      rw [hcongr2]
      rw [phi_symm ((A - 1) * b + 1) (b - 1) ((A - 1) * b - 2 * j) (by omega) (by omega)]
      have hr2 : (A - 1) * b + 1 - 1 - (b - 1) = (A - 2) * b + 1 := by omega
      have hd2 : (A - 1) * b + 1 - 1 - ((A - 1) * b - 2 * j) = 2 * j := by omega
      have hcongr3 := isSingleCycle_phi_congr
        (L1 := (A - 1) * b + 1) (L2 := (A - 1) * b + 1)
        (r1 := (A - 1) * b + 1 - 1 - (b - 1)) (r2 := (A - 2) * b + 1)
        (d1 := (A - 1) * b + 1 - 1 - ((A - 1) * b - 2 * j)) (d2 := 2 * j)
        (by omega) (by omega) rfl (by rw [hr2]) hd2
      rw [hcongr3]
      by_cases hA2 : A = 2
      · subst hA2
        have hcongr4 := isSingleCycle_phi_congr
          (L1 := (2 - 1) * b + 1) (L2 := b + 1)
          (r1 := (2 - 2) * b + 1) (r2 := 1)
          (d1 := 2 * j) (d2 := 2 * j)
          (by omega) (by omega) (by ring) (by simp) rfl
        rw [hcongr4]
        exact phi_one_even (b + 1) j (by omega)
      · have hs2_eq : ((A - 1) * b + 1) - ((A - 2) * b + 1) = b := by omega
        have hd2_lt : 2 * j < ((A - 1) * b + 1) - ((A - 2) * b + 1) := by omega
        refine phi_reduce ((A - 1) * b + 1) ((A - 2) * b + 1) (2 * j)
          (by omega) (by omega) hd2_lt ?_
        have hcongr4 := isSingleCycle_phi_congr
          (L1 := ((A - 1) * b + 1) - ((A - 2) * b + 1)) (L2 := b)
          (r1 := ((A - 2) * b + 1) % (((A - 1) * b + 1) - ((A - 2) * b + 1))) (r2 := 1)
          (d1 := 2 * j) (d2 := 2 * j)
          hd2_lt (by omega) hs2_eq
          (by rw [hs2_eq, Nat.mod_mod, Nat.mul_add_mod_self_right]) rfl
        rw [hcongr4]
        exact phi_one_even b j (by omega)

lemma phi_split_right (L r : ℕ) (hr0 : 0 < r) (hrL : r < L)
    (hs : 2 ≤ L - r) (hg : 2 ≤ Nat.gcd (L - r) (r + 1))
    (hd : L - r + Nat.gcd (L - r) (r + 1) - 2 < L) :
    IsSingleCycle (phiPerm L r (L - r + Nat.gcd (L - r) (r + 1) - 2) hd) := by
  set s := L - r
  set gL := Nat.gcd s (r + 1)
  rw [phi_symm L r (s + gL - 2) hd hrL]
  have hr1 : L - 1 - r = s - 1 := by omega
  have hd1 : L - 1 - (s + gL - 2) = r + 1 - gL := by omega
  have hcongr1 := isSingleCycle_phi_congr
    (L1 := L) (L2 := L) (r1 := L - 1 - r) (r2 := s - 1)
    (d1 := L - 1 - (s + gL - 2)) (d2 := r + 1 - gL)
    (by omega) (by omega) rfl (by rw [hr1]) hd1
  rw [hcongr1]
  have hs1 : L - (s - 1) = r + 1 := by omega
  have hd1_lt : r + 1 - gL < L - (s - 1) := by omega
  refine phi_reduce L (s - 1) (r + 1 - gL) (by omega) (by omega) hd1_lt ?_
  have hgcd_eq : Nat.gcd (r + 1) ((s - 1) % (r + 1) + 1) = gL := by
    have h1 : ((s - 1) % (r + 1) + 1) % (r + 1) = s % (r + 1) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s - 1 + 1 = s by omega]
    rw [← gcd_mod_right (r + 1), h1, gcd_mod_right, Nat.gcd_comm]
  have hcongr2 := isSingleCycle_phi_congr
    (L1 := L - (s - 1)) (L2 := r + 1)
    (r1 := (s - 1) % (L - (s - 1))) (r2 := (s - 1) % (r + 1))
    (d1 := r + 1 - gL) (d2 := (r + 1) - Nat.gcd (r + 1) ((s - 1) % (r + 1) + 1))
    hd1_lt (by have := Nat.gcd_pos_of_pos_left ((s - 1) % (r + 1) + 1) (by omega : 0 < r + 1); omega)
    hs1 (by rw [hs1]) (by rw [hgcd_eq])
  rw [hcongr2]
  exact phi_gcd_max (r + 1) ((s - 1) % (r + 1)) (by omega)

lemma exists_hi_good_aux (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hndiv : ¬ a ∣ b) :
    let g := Nat.gcd a b
    let A := a / g
    let u := b - 2
    let v := b + 2 * ((b - 1) / 2)
    ∀ L0 r0 x y z w : ℕ,
      v < L0 → 0 < r0 → r0 < L0 →
      L0 = x * b + y * g → r0 + w * g = z * b → x * w + y * z = A →
      1 ≤ x → 1 ≤ z → 1 ≤ w →
      a ∣ L0 → a ∣ r0 → Nat.gcd L0 r0 = a →
      ∃ d : ℕ, u ≤ d ∧ d ≤ v ∧ ∃ hd : d < L0, IsSingleCycle (phiPerm L0 r0 d hd) := by
  intro g A u v L0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have hAg : A * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hab_lt : a < b := by
    by_contra h
    have heq : a = b := by omega
    exact hndiv (heq ▸ dvd_refl a)
  induction L0 using Nat.strong_induction_on with
  | _ L0 ih =>
    intro r0 x y z w hLv hr0_pos hr0_lt hL0 hr0 hdet hx hz hw haL har hgcd
    have hzx : z < x := by
      by_contra hle
      have hxz : x ≤ z := by omega
      have hwy : w + y ≤ A := by
        have h1 : w ≤ x * w := Nat.le_mul_of_pos_left w (by omega)
        have h2 : y ≤ y * z := Nat.le_mul_of_pos_right y (by omega)
        omega
      have ha_sub : a ∣ L0 - r0 := Nat.dvd_sub haL har
      have hsub_ge : a ≤ L0 - r0 := Nat.le_of_dvd (by omega) ha_sub
      have hsub_le : L0 - r0 ≤ (y + w) * g := by
        have hxb : x * b ≤ z * b := Nat.mul_le_mul_right b hxz
        have : L0 + w * g = x * b + y * g + w * g := by omega
        have : (y + w) * g = y * g + w * g := Nat.add_mul y w g
        omega
      have hwy_eq : w + y = A := by
        have h1 : A * g ≤ (y + w) * g := by rw [hAg]; omega
        have h2 : A ≤ y + w := Nat.le_of_mul_le_mul_right h1 hg_pos
        omega
      have hxeq1 : x = 1 := by
        by_contra hx1
        have : 2 * w ≤ x * w := Nat.mul_le_mul_right w (by omega)
        have : y ≤ y * z := Nat.le_mul_of_pos_right y (by omega)
        omega
      have hy_lt : y ≤ A - 1 := by omega
      have hyg : y * g ≤ a - g := by
        calc y * g ≤ (A - 1) * g := Nat.mul_le_mul_right g hy_lt
          _ = A * g - g := by rw [Nat.sub_mul, one_mul]
          _ = a - g := by rw [hAg]
      have hL0_le : L0 ≤ v := by
        have : L0 = b + y * g := by rw [hL0, hxeq1, one_mul]
        omega
      omega
    set s := L0 - r0 with hs_def
    have hs_eq : s = (x - z) * b + (y + w) * g := by
      have h1 : (x - z) * b + z * b = x * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hzx)]
      have h2 : (y + w) * g = y * g + w * g := Nat.add_mul y w g
      omega
    have hs_ge : b + 1 ≤ s := by
      have h1 : b ≤ (x - z) * b := Nat.le_mul_of_pos_left b (by omega)
      have h2 : 1 ≤ (y + w) * g := Nat.mul_pos (by omega) hg_pos
      omega
    have ha_s : a ∣ s := Nat.dvd_sub haL har
    by_cases hsv : v < s
    · set q := r0 / s
      set r1 := r0 % s
      set x1 := x - z
      set y1 := y + w
      have hqx1_lt : q * x1 < z := by
        by_contra hle
        have hge : z ≤ q * x1 := by omega
        have hqs_le : q * s ≤ r0 := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le r0 s
        have hqs_ge : z * b ≤ q * s := by
          calc z * b ≤ (q * x1) * b := Nat.mul_le_mul_right b hge
            _ = q * (x1 * b) := Nat.mul_assoc q x1 b
            _ ≤ q * (x1 * b + y1 * g) := Nat.mul_le_mul_left q (Nat.le_add_right _ _)
            _ = q * s := by rw [← hs_eq]
        have : 1 ≤ w * g := Nat.mul_pos hw hg_pos
        omega
      set z1 := z - q * x1
      set w1 := w + q * y1
      have hgcd1 : Nat.gcd s r1 = a := by
        rw [gcd_mod_right, gcd_sub_left_of_le (le_of_lt hr0_lt), hgcd]
      have hr1_pos : 0 < r1 := by
        by_contra h0
        have hr10 : r1 = 0 := by omega
        rw [hr10, Nat.gcd_zero_right] at hgcd1
        omega
      have hr1_lt : r1 < s := Nat.mod_lt r0 (by omega)
      have har1 : a ∣ r1 := by
        have h1 : s * q + r1 = r0 := Nat.div_add_mod r0 s
        have h2 : a ∣ s * q := dvd_mul_of_dvd_left ha_s q
        have h3 : r1 = r0 - s * q := by omega
        rw [h3]; exact Nat.dvd_sub har h2
      have hr1_eq : r1 + w1 * g = z1 * b := by
        have hdiv : q * s + r1 = r0 := by rw [Nat.mul_comm]; exact Nat.div_add_mod r0 s
        have hmul1 : q * s = q * x1 * b + q * y1 * g := by
          rw [hs_eq, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
        have hmul2 : z1 * b + q * x1 * b = z * b := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hqx1_lt)]
        have hmul3 : w1 * g = w * g + q * y1 * g := Nat.add_mul w (q * y1) g
        omega
      have hdet1 : x1 * w1 + y1 * z1 = A := by
        change (x - z) * (w + q * (y + w)) + (y + w) * (z - q * (x - z)) = A
        have hqx1_le : q * (x - z) ≤ z := le_of_lt hqx1_lt
        zify [le_of_lt hzx, hqx1_le] at hdet ⊢
        linear_combination hdet
      obtain ⟨d, hdu, hdv, hds, hcyc⟩ := ih s (by omega) r1 x1 y1 z1 w1
        hsv hr1_pos hr1_lt hs_eq hr1_eq hdet1 (by omega) (by omega) (by omega) ha_s har1 hgcd1
      exact ⟨d, hdu, hdv, by omega, phi_reduce L0 r0 d hr0_pos hr0_lt hds hcyc⟩
    · set gL := Nat.gcd s (r0 + 1)
      have hgL_pos : 0 < gL := Nat.gcd_pos_of_pos_left (r0 + 1) (by omega)
      by_cases hcase : u ≤ s - gL
      · refine ⟨s - gL, hcase, by omega, by omega, ?_⟩
        refine phi_reduce L0 r0 (s - gL) hr0_pos hr0_lt (by omega) ?_
        have hgcd_mod : Nat.gcd s (r0 % s + 1) = gL := by
          have h1 : (r0 % s + 1) % s = (r0 + 1) % s := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [← gcd_mod_right s (r0 % s + 1), h1, gcd_mod_right]
        have hcongr := isSingleCycle_phi_congr
          (L1 := s) (L2 := s) (r1 := r0 % s) (r2 := r0 % s)
          (d1 := s - gL) (d2 := s - Nat.gcd s (r0 % s + 1))
          (by omega) (by have := Nat.gcd_pos_of_pos_left (r0 % s + 1) (by omega : 0 < s); omega)
          rfl rfl (by rw [hgcd_mod])
        rw [hcongr]
        exact phi_gcd_max s (r0 % s) (by omega)
      · have hgL_ge : 2 ≤ gL := by omega
        have hcop : Nat.Coprime a gL := by
          have hd1 : Nat.gcd a gL ∣ r0 := dvd_trans (Nat.gcd_dvd_left a gL) har
          have hd2 : Nat.gcd a gL ∣ r0 + 1 := dvd_trans (Nat.gcd_dvd_right a gL) (Nat.gcd_dvd_right s (r0 + 1))
          have hd3 : Nat.gcd a gL ∣ 1 := by
            have := Nat.dvd_sub hd2 hd1
            simpa using this
          exact Nat.eq_one_of_dvd_one hd3
        have hmul_dvd : a * gL ∣ s := hcop.mul_dvd_of_dvd_of_dvd ha_s (Nat.gcd_dvd_left s (r0 + 1))
        have hmul_le : a * gL ≤ s := Nat.le_of_dvd (by omega) hmul_dvd
        have h3gL : 3 * gL ≤ s := le_trans (Nat.mul_le_mul_right gL ha) hmul_le
        have hdv : s + gL - 2 ≤ v := by omega
        have hd_lt : s + gL - 2 < L0 := by omega
        refine ⟨s + gL - 2, by omega, hdv, hd_lt, ?_⟩
        exact phi_split_right L0 r0 hr0_pos hr0_lt (by omega) hgL_ge hd_lt

lemma exists_hi_good (a b c : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hndiv : ¬ a ∣ b)
    (hc1 : 1 ≤ c) (hcA : c < a / Nat.gcd a b)
    (har : a ∣ c * b - Nat.gcd a b)
    (hgcd : Nat.gcd ((a / Nat.gcd a b) * b) (c * b - Nat.gcd a b) = a) :
    ∃ d : ℕ, b - 2 ≤ d ∧ d ≤ b + 2 * ((b - 1) / 2) ∧
      ∃ hd : d < (a / Nat.gcd a b) * b,
        IsSingleCycle (phiPerm ((a / Nat.gcd a b) * b) (c * b - Nat.gcd a b) d hd) := by
  set g := Nat.gcd a b
  set A := a / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have hAg : A * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hA2 : 2 ≤ A := by omega
  have hg_lt_b : g < b := by
    have h1 : g ≤ a := Nat.gcd_le_left b (by omega)
    have h2 : a < b := by
      by_contra h
      exact hndiv ((show a = b by omega) ▸ dvd_refl a)
    omega
  have haL : a ∣ A * b := by
    have hgb : g ∣ b := Nat.gcd_dvd_right a b
    obtain ⟨B, hB⟩ := hgb
    refine ⟨B, ?_⟩
    calc A * b = A * (g * B) := by rw [hB]
      _ = (A * g) * B := by ring
      _ = a * B := by rw [hAg]
  have hLv : b + 2 * ((b - 1) / 2) < A * b := by
    have h1 : 2 * ((b - 1) / 2) ≤ b - 1 := by omega
    have h2 : 2 * b ≤ A * b := Nat.mul_le_mul_right b hA2
    omega
  have hgb_lt_cb : g < c * b := by
    have : b ≤ c * b := Nat.le_mul_of_pos_left b hc1
    omega
  have hr0_pos : 0 < c * b - g := by omega
  have hr0_lt : c * b - g < A * b := by
    have : c * b < A * b := Nat.mul_lt_mul_of_pos_right hcA (by omega)
    omega
  have hr0_eq : (c * b - g) + 1 * g = c * b := by
    rw [one_mul]
    exact Nat.sub_add_cancel (le_of_lt hgb_lt_cb)
  exact exists_hi_good_aux a b ha hab hndiv (A * b) (c * b - g) A 0 c 1
    hLv hr0_pos hr0_lt (by ring) hr0_eq (by ring) (by omega) hc1 (by omega) haL har hgcd

-- Stage B1 first half: V2, QPath, shift, cosetIdx, termVert, cardinality

abbrev V2 (a b : ℕ) := ZMod a × ZMod b

def dirVec {a b : ℕ} (d : Bool) : V2 a b :=
  if d then (0, 1) else (1, 0)

lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have : Fact (1 < n) := ⟨by omega⟩
  exact one_ne_zero

lemma dirVec_ne_zero {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (d : Bool) :
    dirVec (a := a) (b := b) d ≠ (0, 0) := by
  cases d
  · simp only [dirVec, Bool.false_eq_true, ↓reduceIte, ne_eq, Prod.mk.injEq]
    intro h
    exact zmod_one_ne_zero ha h.1
  · simp only [dirVec, ↓reduceIte, ne_eq, Prod.mk.injEq]
    intro h
    exact zmod_one_ne_zero hb h.2

lemma dirVec_injective {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {d1 d2 : Bool}
    (h : dirVec (a := a) (b := b) d1 = dirVec d2) : d1 = d2 := by
  cases d1 <;> cases d2
  · rfl
  · simp only [dirVec, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    exact False.elim (zmod_one_ne_zero ha h.1)
  · simp only [dirVec, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    exact False.elim (zmod_one_ne_zero hb h.2)
  · rfl

lemma bool_not_eq_self (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

lemma bool_eq_not_iff (b1 b2 : Bool) : b1 = (!b2) ↔ b1 ≠ b2 := by
  cases b1 <;> cases b2 <;> decide

structure QPath (a b : ℕ) where
  iota : V2 a b
  tau : V2 a b
  dir : V2 a b → Bool
  stepPerm : Equiv.Perm (V2 a b)
  step_eq : ∀ v, stepPerm v = if v = tau then iota else v + dirVec (dir v)

def QPath.delta2 {a b : ℕ} [NeZero a] [NeZero b] (q : QPath a b) : ℕ :=
  (Finset.univ.filter fun v : V2 a b => v ≠ q.tau ∧ q.dir v = true).card

def QPath.shift {a b : ℕ} (q : QPath a b) (s : V2 a b) : QPath a b where
  iota := q.iota + s
  tau := q.tau + s
  dir v := q.dir (v - s)
  stepPerm := (Equiv.addRight s).symm.trans (q.stepPerm.trans (Equiv.addRight s))
  step_eq := by
    intro v
    have hstep : ((Equiv.addRight s).symm.trans (q.stepPerm.trans (Equiv.addRight s))) v =
        q.stepPerm (v - s) + s := by
      simp [Equiv.addRight, sub_eq_add_neg]
    rw [hstep, q.step_eq (v - s)]
    by_cases h : v - s = q.tau
    · have hv : v = q.tau + s := eq_add_of_sub_eq h
      rw [if_pos h, if_pos hv]
    · have hv : v ≠ q.tau + s := fun hv => h (sub_eq_of_eq_add hv)
      rw [if_neg h, if_neg hv, sub_add_eq_add_sub, sub_add_cancel]

lemma QPath.shift_delta2 {a b : ℕ} [NeZero a] [NeZero b] (q : QPath a b) (s : V2 a b) :
    (q.shift s).delta2 = q.delta2 := by
  unfold QPath.delta2
  refine Finset.card_bij (fun v _ => v - s) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_, hv.2.2⟩
    intro h
    exact hv.2.1 (eq_add_of_sub_eq h)
  · intro v1 _ v2 _ h
    exact sub_left_inj.mp h
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨w + s, ?_, add_sub_cancel_right w s⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h; exact hw.2.1 (add_right_cancel h)
    · simpa [QPath.shift] using hw.2.2

lemma QPath.shift_isSingleCycle {a b : ℕ} (q : QPath a b) (s : V2 a b) :
    IsSingleCycle (q.shift s).stepPerm ↔ IsSingleCycle q.stepPerm := by
  constructor
  · intro h
    refine isSingleCycle_of_conj (Equiv.addRight s).symm _ _ (fun x => ?_) h
    simp only [QPath.shift, Equiv.trans_apply, Equiv.symm_apply_apply]
  · intro h
    refine isSingleCycle_of_conj (Equiv.addRight s) _ _ (fun x => ?_) h
    simp only [QPath.shift, Equiv.trans_apply, Equiv.symm_apply_apply]

def cosetIdx (a b : ℕ) [NeZero a] [NeZero b] (v : V2 a b) : ℕ :=
  (v.1.val + v.2.val) % Nat.gcd a b

lemma cosetIdx_lt (a b : ℕ) [NeZero a] [NeZero b] (v : V2 a b) :
    cosetIdx a b v < Nat.gcd a b :=
  Nat.mod_lt _ (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero (NeZero.ne a)))

lemma cosetIdx_zero (a b : ℕ) [NeZero a] [NeZero b] :
    cosetIdx a b (0, 0) = 0 := by
  simp [cosetIdx]

lemma cosetIdx_add_dirVec (a b : ℕ) [NeZero a] [NeZero b] (v : V2 a b) (d : Bool) :
    cosetIdx a b (v + dirVec d) = (cosetIdx a b v + 1) % Nat.gcd a b := by
  set g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  cases d
  · simp only [cosetIdx, dirVec, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add, add_zero]
    have h1 : (v.1 + (1 : ZMod a)).val % g = (v.1.val + 1) % g := by
      have hcast : ((v.1.val + 1 : ℕ) : ZMod a) = v.1 + 1 := by simp
      rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hga]
    calc ((v.1 + 1).val + v.2.val) % g
        = ((v.1 + 1).val % g + v.2.val % g) % g := Nat.add_mod _ _ g
      _ = ((v.1.val + 1) % g + v.2.val % g) % g := by rw [h1]
      _ = (v.1.val + 1 + v.2.val) % g := (Nat.add_mod _ _ g).symm
      _ = (v.1.val + v.2.val + 1) % g := by ring_nf
      _ = ((v.1.val + v.2.val) % g + 1) % g := (Nat.mod_add_mod _ g 1).symm
  · simp only [cosetIdx, dirVec, ↓reduceIte, Prod.fst_add, Prod.snd_add, add_zero]
    have h1 : (v.2 + (1 : ZMod b)).val % g = (v.2.val + 1) % g := by
      have hcast : ((v.2.val + 1 : ℕ) : ZMod b) = v.2 + 1 := by simp
      rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hgb]
    calc (v.1.val + (v.2 + 1).val) % g
        = (v.1.val % g + (v.2 + 1).val % g) % g := Nat.add_mod _ _ g
      _ = (v.1.val % g + (v.2.val + 1) % g) % g := by rw [h1]
      _ = (v.1.val + (v.2.val + 1)) % g := (Nat.add_mod _ _ g).symm
      _ = (v.1.val + v.2.val + 1) % g := by ring_nf
      _ = ((v.1.val + v.2.val) % g + 1) % g := (Nat.mod_add_mod _ g 1).symm

lemma cosetIdx_add_step (a b : ℕ) [NeZero a] [NeZero b] (v : V2 a b) :
    cosetIdx a b (v + ((1 : ZMod a), (-1 : ZMod b))) = cosetIdx a b v := by
  have h1 := cosetIdx_add_dirVec a b (v + ((0 : ZMod a), (-1 : ZMod b))) false
  have h2 := cosetIdx_add_dirVec a b (v + ((0 : ZMod a), (-1 : ZMod b))) true
  have heq1 : v + ((0 : ZMod a), (-1 : ZMod b)) + dirVec false = v + ((1 : ZMod a), (-1 : ZMod b)) := by
    ext <;> simp [dirVec]
  have heq2 : v + ((0 : ZMod a), (-1 : ZMod b)) + dirVec true = v := by
    ext <;> simp [dirVec]
  rw [heq1] at h1
  rw [heq2] at h2
  exact h1.trans h2.symm

def termVert (a b : ℕ) (i : ℕ) : V2 a b :=
  (-((i + 1 : ℕ) : ZMod a), (i : ZMod b))

lemma termVert_succ (a b i : ℕ) :
    termVert a b (i + 1) = termVert a b i + ((-1 : ZMod a), (1 : ZMod b)) := by
  ext
  · simp only [termVert, Prod.fst_add, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [termVert, Prod.snd_add, Nat.cast_add, Nat.cast_one]

lemma termVert_mod_L (a b i : ℕ) (ha : 0 < a) (_hb : 0 < b) :
    termVert a b (i % (a * b / Nat.gcd a b)) = termVert a b i := by
  set g := Nat.gcd a b
  set L := a * b / g
  have hLa : a ∣ L := by
    obtain ⟨B, hB⟩ := Nat.gcd_dvd_right a b
    refine ⟨B, ?_⟩
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
    have h1 : a * b = g * (a * B) := by rw [hB]; ring
    rw [show L = a * b / g from rfl, h1, Nat.mul_div_cancel_left _ hg_pos]
  have hLb : b ∣ L := by
    obtain ⟨A, hA⟩ := Nat.gcd_dvd_left a b
    refine ⟨A, ?_⟩
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
    have h1 : a * b = g * (b * A) := by rw [hA]; ring
    rw [show L = a * b / g from rfl, h1, Nat.mul_div_cancel_left _ hg_pos]
  have hdiv := Nat.div_add_mod i L
  obtain ⟨ka, hka⟩ := hLa
  obtain ⟨kb, hkb⟩ := hLb
  have hL_a : ((L : ℕ) : ZMod a) = 0 := by rw [hka]; push_cast; simp
  have hL_b : ((L : ℕ) : ZMod b) = 0 := by rw [hkb]; push_cast; simp
  have h1 : ((i % L : ℕ) : ZMod a) = (i : ZMod a) := by
    conv_rhs => rw [← hdiv]
    push_cast; simp [hL_a]
  have h2 : ((i % L : ℕ) : ZMod b) = (i : ZMod b) := by
    conv_rhs => rw [← hdiv]
    push_cast; simp [hL_b]
  ext
  · simp only [termVert, Nat.cast_add, Nat.cast_one, h1]
  · simp only [termVert, h2]

lemma cosetIdx_termVert (a b : ℕ) [NeZero a] [NeZero b] (i : ℕ) :
    cosetIdx a b (termVert a b i) = Nat.gcd a b - 1 := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero (NeZero.ne a))
  have h0 : cosetIdx a b (termVert a b 0) = g - 1 := by
    have h0step := cosetIdx_add_dirVec a b (termVert a b 0) false
    have heq : termVert a b 0 + dirVec false = (0, 0) := by
      ext <;> simp [termVert, dirVec]
    rw [heq, cosetIdx_zero] at h0step
    have hlt := cosetIdx_lt a b (termVert a b 0)
    have : g ∣ cosetIdx a b (termVert a b 0) + 1 := Nat.dvd_of_mod_eq_zero h0step.symm
    have hle : g ≤ cosetIdx a b (termVert a b 0) + 1 := Nat.le_of_dvd (by omega) this
    omega
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [termVert_succ]
    have hinv := cosetIdx_add_step a b (termVert a b i + ((-1 : ZMod a), (1 : ZMod b)))
    have heq : termVert a b i + ((-1 : ZMod a), (1 : ZMod b)) + ((1 : ZMod a), (-1 : ZMod b)) = termVert a b i := by
      ext <;> simp
    rw [heq] at hinv
    exact hinv.symm.trans ih

lemma termVert_injOn_Fin (a b : ℕ) (ha : 0 < a) (_hb : 0 < b) :
    Function.Injective (fun i : Fin (a * b / Nat.gcd a b) => termVert a b i.val) := by
  intro i j hij
  wlog hle : i.val ≤ j.val generalizing i j
  · exact (this hij.symm (by omega)).symm
  apply Fin.ext
  have h1 : (-((i.val + 1 : ℕ) : ZMod a)) = (-((j.val + 1 : ℕ) : ZMod a)) := congrArg Prod.fst hij
  have h2 : ((i.val : ℕ) : ZMod b) = ((j.val : ℕ) : ZMod b) := congrArg Prod.snd hij
  have h1' : ((i.val : ℕ) : ZMod a) = ((j.val : ℕ) : ZMod a) := by
    have := neg_inj.mp h1
    push_cast at this
    exact add_right_cancel this
  rw [ZMod.natCast_eq_natCast_iff] at h1' h2
  have hlcm : Nat.lcm a b = a * b / Nat.gcd a b := by
    have := Nat.gcd_mul_lcm a b
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
    exact (Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hg_pos) this).symm
  have hdvd_a : a ∣ j.val - i.val := (Nat.modEq_iff_dvd' hle).mp h1'
  have hdvd_b : b ∣ j.val - i.val := (Nat.modEq_iff_dvd' hle).mp h2
  have hdvd_lcm : Nat.lcm a b ∣ j.val - i.val := Nat.lcm_dvd hdvd_a hdvd_b
  rw [hlcm] at hdvd_lcm
  have hlt : j.val - i.val < a * b / Nat.gcd a b := by omega
  have hzero : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_lcm hlt
  omega

lemma card_coset (a b : ℕ) [NeZero a] [NeZero b] (c : ℕ) (hc : c < Nat.gcd a b) :
    (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c).card = a * b / Nat.gcd a b := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero (NeZero.ne a))
  have hshift : ∀ k < g,
      (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = k).card =
        (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = 0).card := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih (by omega)]
      refine Finset.card_bij (fun v _ => v - dirVec false) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hstep := cosetIdx_add_dirVec a b (v - dirVec false) false
        rw [sub_add_cancel, hv] at hstep
        have hlt := cosetIdx_lt a b (v - dirVec false)
        by_cases hlt' : cosetIdx a b (v - dirVec false) + 1 < g
        · rw [Nat.mod_eq_of_lt hlt'] at hstep; omega
        · have heq : cosetIdx a b (v - dirVec false) + 1 = g := by omega
          rw [heq, Nat.mod_self] at hstep; omega
      · intro v1 _ v2 _ h; exact sub_left_inj.mp h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨w + dirVec false, ?_, add_sub_cancel_right w _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [cosetIdx_add_dirVec, hw, Nat.mod_eq_of_lt hk]
  have hsum : ∑ k ∈ Finset.range g,
      (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = k).card = a * b := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.range g).biUnion (fun k => Finset.univ.filter fun v : V2 a b => cosetIdx a b v = k) = Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨cosetIdx a b v, cosetIdx_lt a b v, rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
  have hsum2 : ∑ k ∈ Finset.range g,
      (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = k).card =
      g * (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = 0).card := by
    have hcongr : ∑ k ∈ Finset.range g,
        (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = k).card =
        ∑ _k ∈ Finset.range g, (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = 0).card := by
      refine Finset.sum_congr rfl fun k hk => hshift k (Finset.mem_range.mp hk)
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hshift c hc]
  have hmul : g * (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = 0).card = a * b :=
    hsum2.symm.trans hsum
  exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hg_pos) hmul

lemma exists_termVert_of_coset (a b : ℕ) [NeZero a] [NeZero b] (v : V2 a b)
    (hv : cosetIdx a b v = Nat.gcd a b - 1) :
    ∃ i : Fin (a * b / Nat.gcd a b), termVert a b i.val = v := by
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set S := Finset.univ.filter fun w : V2 a b => cosetIdx a b w = g - 1
  set f : Fin (a * b / g) → V2 a b := fun i => termVert a b i.val
  have hsub : Finset.univ.image f ⊆ S := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cosetIdx_termVert a b i.val
  have hcard : (Finset.univ.image f).card = S.card := by
    rw [Finset.card_image_of_injective _ (termVert_injOn_Fin a b ha hb),
        Finset.card_univ, Fintype.card_fin]
    exact (card_coset a b (g - 1) (by omega)).symm
  have heq : Finset.univ.image f = S := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hvS : v ∈ Finset.univ.image f := by
    rw [heq]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvS
  exact ⟨i, hi⟩
-- Stage B1 second half: exists_c_coprime, exists_alpha, bridge, buildH, complement adjustment

lemma exists_c_coprime (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hndiv : ¬ a ∣ b) :
    let g := Nat.gcd a b
    let A := a / g
    ∃ c : ℕ, 1 ≤ c ∧ c < A ∧ Nat.Coprime c A ∧ a ∣ c * b - g ∧
      Nat.gcd (A * b) (c * b - g) = a ∧ (c * b : ZMod a) = (g : ZMod a) := by
  intro g A
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have hAg : A * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  set B := b / g
  have hBg : B * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hA2 : 2 ≤ A := by
    by_contra h
    have hA1 : A = 1 := by
      have : 0 < A := Nat.div_pos (Nat.gcd_le_left b (by omega)) hg_pos
      omega
    have hga : g = a := by rw [← hAg, hA1, one_mul]
    exact hndiv (hga ▸ Nat.gcd_dvd_right a b)
  have hcopAB : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg_pos
  have : NeZero A := ⟨by omega⟩
  set c := ((B : ZMod A)⁻¹).val
  have hcA : c < A := ZMod.val_lt _
  have hmul : ((c * B : ℕ) : ZMod A) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm, ZMod.mul_inv_eq_gcd, ZMod.val_natCast]
    have hgcd1 : Nat.gcd (B % A) A = 1 := by
      rw [Nat.gcd_comm, gcd_mod_right]
      exact hcopAB.gcd_eq_one
    rw [hgcd1, Nat.cast_one]
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, zero_mul, Nat.cast_zero] at hmul
    exact zmod_one_ne_zero hA2 hmul.symm
  have hB1 : 1 ≤ B := Nat.div_pos (Nat.gcd_le_right a (by omega)) hg_pos
  have hcB1 : 1 ≤ c * B := Nat.mul_pos hc1 hB1
  have hdvdA : A ∣ c * B - 1 := by
    have hcast : (((c * B - 1 : ℕ) : ZMod A)) = 0 := by
      rw [Nat.cast_sub hcB1, hmul, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff (c * B - 1) A).mp hcast
  obtain ⟨k, hk⟩ := hdvdA
  have hcB_eq : c * B = A * k + 1 := by omega
  have hcop_cA : Nat.Coprime c A := by
    have hd1 : Nat.gcd c A ∣ c * B := dvd_mul_of_dvd_left (Nat.gcd_dvd_left c A) B
    have hd2 : Nat.gcd c A ∣ A * k := dvd_mul_of_dvd_left (Nat.gcd_dvd_right c A) k
    have hd3 : Nat.gcd c A ∣ 1 := by
      have := Nat.dvd_sub hd1 hd2
      rw [show c * B - A * k = 1 by omega] at this
      exact this
    exact Nat.eq_one_of_dvd_one hd3
  have hcop_Bk : Nat.Coprime B k := by
    have hd1 : Nat.gcd B k ∣ c * B := dvd_mul_of_dvd_right (Nat.gcd_dvd_left B k) c
    have hd2 : Nat.gcd B k ∣ A * k := dvd_mul_of_dvd_right (Nat.gcd_dvd_right B k) A
    have hd3 : Nat.gcd B k ∣ 1 := by
      have := Nat.dvd_sub hd1 hd2
      rw [show c * B - A * k = 1 by omega] at this
      exact this
    exact Nat.eq_one_of_dvd_one hd3
  have hcb_sub : c * b - g = a * k := by
    calc c * b - g = c * (B * g) - 1 * g := by rw [hBg, one_mul]
      _ = (c * B - 1) * g := by rw [Nat.sub_mul, Nat.mul_assoc]
      _ = (A * k) * g := by rw [hk]
      _ = (A * g) * k := by ring
      _ = a * k := by rw [hAg]
  have ha_dvd : a ∣ c * b - g := ⟨k, hcb_sub⟩
  have hAb_eq : A * b = a * B := by
    calc A * b = A * (B * g) := by rw [hBg]
      _ = (A * g) * B := by ring
      _ = a * B := by rw [hAg]
  have hgcd_eq : Nat.gcd (A * b) (c * b - g) = a := by
    rw [hAb_eq, hcb_sub, Nat.gcd_mul_left, hcop_Bk.gcd_eq_one, mul_one]
  have hcast_eq : ((c * b : ℕ) : ZMod a) = (g : ZMod a) := by
    have hg_le : g ≤ c * b := by
      calc g = 1 * g := (one_mul g).symm
        _ ≤ B * g := Nat.mul_le_mul_right g hB1
        _ = b := hBg
        _ ≤ c * b := Nat.le_mul_of_pos_left b hc1
    have hcb : c * b = a * k + g := by omega
    rw [hcb]
    push_cast
    simp
  refine ⟨c, hc1, hcA, hcop_cA, ha_dvd, hgcd_eq, ?_⟩
  simpa using hcast_eq

lemma exists_alpha (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∃ α : ℕ, α < a * b / Nat.gcd a b ∧ b ∣ α ∧ (α : ZMod a) = (Nat.gcd a b : ZMod a) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have hL_eq : a * b / g = (a / g) * b := by
    have h1 : a * b = g * ((a / g) * b) := by
      have := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
      calc a * b = (g * (a / g)) * b := by rw [this]
        _ = g * ((a / g) * b) := by ring
    rw [h1, Nat.mul_div_cancel_left _ hg_pos]
  by_cases hdiv : a ∣ b
  · refine ⟨0, ?_, dvd_zero b, ?_⟩
    · rw [hL_eq]
      have h1 : 1 ≤ a / g := Nat.div_pos (Nat.gcd_le_left b (by omega)) hg_pos
      nlinarith
    · have hga : g = a := Nat.gcd_eq_left hdiv
      rw [hga, Nat.cast_zero, ZMod.natCast_self]
  · obtain ⟨c, _, hcA, _, _, _, hcast⟩ := exists_c_coprime a b ha hab hdiv
    refine ⟨c * b, ?_, dvd_mul_left b c, ?_⟩
    · rw [hL_eq]
      exact Nat.mul_lt_mul_of_pos_right hcA (by omega)
    · simpa using hcast

lemma QPath.isSingleCycle_of_phi {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (q : QPath a b) (α : ℕ)
    (hα_lt : α < a * b / Nat.gcd a b) (hα_b : b ∣ α)
    (hα_a : (α : ZMod a) = (Nat.gcd a b : ZMod a)) :
    let g := Nat.gcd a b
    let L := a * b / g
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    let t0 := q.delta2 / L
    let d0 := q.delta2 % L
    have hd0 : d0 < L := by
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
      have hL_pos : 0 < L := by
        have h1 : g ≤ a := Nat.gcd_le_left b (by omega)
        exact Nat.div_pos (by nlinarith) hg_pos
      exact Nat.mod_lt _ hL_pos
    IsSingleCycle (phiPerm L ((t0 + (L - α)) % L) d0 hd0) →
      IsSingleCycle q.stepPerm := by
  intro g L _ _ t0 d0 hd0 hphi
  -- Reduce to q.iota = (0, 0) via shift
  have hshift := q.shift_isSingleCycle (-q.iota)
  rw [← hshift]
  set q0 := q.shift (-q.iota)
  have hq0_iota : q0.iota = (0, 0) := add_neg_cancel q.iota
  have hq0_delta2 : q0.delta2 = q.delta2 := q.shift_delta2 (-q.iota)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have hL_pos : 0 < L := by
    have h1 : g ≤ a := Nat.gcd_le_left b (by omega)
    exact Nat.div_pos (by nlinarith) hg_pos
  have hgL : g * L = a * b := Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b)
  -- Step 1: q0.tau lies in C_{g - 1}
  have htau_coset : cosetIdx a b q0.tau = g - 1 := by
    by_contra hne
    set C0 := Finset.univ.filter fun v : V2 a b => cosetIdx a b v = 0
    set Cg := Finset.univ.filter fun v : V2 a b => cosetIdx a b v = g - 1
    have hsub : insert q0.tau Cg ⊆ Finset.univ.filter fun v : V2 a b => q0.stepPerm v ∈ C0 := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C0]
      rcases Finset.mem_insert.mp hv with rfl | hvCg
      · rw [q0.step_eq, if_pos rfl, hq0_iota, cosetIdx_zero]
      · simp only [Cg, Finset.mem_filter, Finset.mem_univ, true_and] at hvCg
        have hv_ne : v ≠ q0.tau := fun h => hne (h ▸ hvCg)
        rw [q0.step_eq, if_neg hv_ne, cosetIdx_add_dirVec, hvCg,
            show g - 1 + 1 = g by omega, Nat.mod_self]
    have hnotmem : q0.tau ∉ Cg := by
      simp only [Cg, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hne
    have hcard_lhs : (insert q0.tau Cg).card = L + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, card_coset a b (g - 1) (by omega)]
    have hcard_rhs : (Finset.univ.filter fun v : V2 a b => q0.stepPerm v ∈ C0).card = L := by
      have hbij : (Finset.univ.filter fun v : V2 a b => q0.stepPerm v ∈ C0).card = C0.card := by
        refine Finset.card_bij (fun v _ => q0.stepPerm v) ?_ ?_ ?_
        · intro v hv; exact (Finset.mem_filter.mp hv).2
        · intro v1 _ v2 _ h; exact q0.stepPerm.injective h
        · intro w hw
          refine ⟨q0.stepPerm.symm w, ?_, Equiv.apply_symm_apply _ _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact hw
      rw [hbij, card_coset a b 0 hg_pos]
    have hle := Finset.card_le_card hsub
    omega
  -- Step 2: cosetIdx advances by +1 mod g for every vertex
  have hstep_coset : ∀ v : V2 a b, cosetIdx a b (q0.stepPerm v) = (cosetIdx a b v + 1) % g := by
    intro v
    rw [q0.step_eq]
    by_cases hv : v = q0.tau
    · rw [if_pos hv, hq0_iota, cosetIdx_zero, hv, htau_coset, show g - 1 + 1 = g by omega, Nat.mod_self]
    · rw [if_neg hv, cosetIdx_add_dirVec]
  -- Step 3: monotonicity along (-1, 1)
  have hmono : ∀ v : V2 a b, v ≠ q0.tau → v + ((1 : ZMod a), (-1 : ZMod b)) ≠ q0.tau →
      q0.dir v = false → q0.dir (v + ((1 : ZMod a), (-1 : ZMod b))) = false := by
    intro v hv1 hv2 hdv
    by_contra htrue
    have hdt : q0.dir (v + ((1 : ZMod a), (-1 : ZMod b))) = true := by
      cases h : q0.dir (v + ((1 : ZMod a), (-1 : ZMod b)))
      · exact False.elim (htrue h)
      · rfl
    have heq : q0.stepPerm v = q0.stepPerm (v + ((1 : ZMod a), (-1 : ZMod b))) := by
      rw [q0.step_eq v, if_neg hv1, hdv, q0.step_eq _, if_neg hv2, hdt]
      ext <;> simp [dirVec]
    have hinj := q0.stepPerm.injective heq
    have hzero : ((1 : ZMod a), (-1 : ZMod b)) = (0, 0) := by
      have := congrArg (fun x => x - v) hinj
      simpa using this.symm
    exact zmod_one_ne_zero ha (congrArg Prod.fst hzero)
  -- Step 4: q0.dir is constant on each coset c < g - 1
  have hconst_coset : ∀ c < g - 1, ∃ bc : Bool, ∀ v : V2 a b, cosetIdx a b v = c → q0.dir v = bc := by
    intro c hc
    have hL_mul : ∀ v : V2 a b, ∀ n : ℕ,
        cosetIdx a b v = c →
        cosetIdx a b (v + ((n : ZMod a), (-(n : ZMod b)))) = c := by
      intro v n hv
      induction n with
      | zero =>
        simp only [Nat.cast_zero, neg_zero]
        have : v + ((0 : ZMod a), (0 : ZMod b)) = v := add_zero v
        rw [this]; exact hv
      | succ n ih =>
        have heq : v + (((n + 1 : ℕ) : ZMod a), -((n + 1 : ℕ) : ZMod b)) =
            (v + ((n : ZMod a), -(n : ZMod b))) + ((1 : ZMod a), (-1 : ZMod b)) := by
          ext
          · simp only [Prod.fst_add, Nat.cast_add, Nat.cast_one]; ring
          · simp only [Prod.snd_add, Nat.cast_add, Nat.cast_one]; ring
        rw [heq, cosetIdx_add_step]
        exact ih
    have hfalse_step : ∀ v : V2 a b, cosetIdx a b v = c → q0.dir v = false →
        q0.dir (v + ((1 : ZMod a), (-1 : ZMod b))) = false := by
      intro v hv hdv
      refine hmono v (fun h => by rw [h, htau_coset] at hv; omega) ?_ hdv
      intro h
      have := cosetIdx_add_step a b v
      rw [h, htau_coset, hv] at this
      omega
    have hfalse_iter : ∀ v : V2 a b, ∀ n : ℕ, cosetIdx a b v = c → q0.dir v = false →
        q0.dir (v + ((n : ZMod a), -(n : ZMod b))) = false := by
      intro v n hv hdv
      induction n with
      | zero =>
        simp only [Nat.cast_zero, neg_zero]
        have : v + ((0 : ZMod a), (0 : ZMod b)) = v := add_zero v
        rw [this]; exact hdv
      | succ n ih =>
        have heq : v + (((n + 1 : ℕ) : ZMod a), -((n + 1 : ℕ) : ZMod b)) =
            (v + ((n : ZMod a), -(n : ZMod b))) + ((1 : ZMod a), (-1 : ZMod b)) := by
          ext
          · simp only [Prod.fst_add, Nat.cast_add, Nat.cast_one]; ring
          · simp only [Prod.snd_add, Nat.cast_add, Nat.cast_one]; ring
        rw [heq]
        exact hfalse_step _ (hL_mul v n hv) ih
    set v0 : V2 a b := ((c : ZMod a), (0 : ZMod b))
    have hreach_c : ∀ v : V2 a b, cosetIdx a b v = c →
        ∃ n : ℕ, v = v0 + ((n : ZMod a), -(n : ZMod b)) := by
      intro v hv
      set w : V2 a b := v - (((c + 1 : ℕ) : ZMod a), 0)
      have hw_coset : cosetIdx a b w = g - 1 := by
        have hstep_add : ∀ k : ℕ, ∀ u : V2 a b,
            cosetIdx a b (u + ((k : ZMod a), 0)) = (cosetIdx a b u + k) % g := by
          intro k
          induction k with
          | zero =>
            intro u
            simp only [Nat.cast_zero, add_zero]
            have : u + ((0 : ZMod a), (0 : ZMod b)) = u := add_zero u
            rw [this, Nat.mod_eq_of_lt (cosetIdx_lt a b u)]
          | succ k ih =>
            intro u
            have heq : u + (((k + 1 : ℕ) : ZMod a), 0) = (u + ((k : ZMod a), 0)) + dirVec false := by
              ext <;> simp [dirVec, add_assoc]
            rw [heq, cosetIdx_add_dirVec, ih, Nat.mod_add_mod, Nat.add_assoc]
        have h1 := hstep_add (c + 1) w
        have h2 : w + (((c + 1 : ℕ) : ZMod a), 0) = v := sub_add_cancel v _
        rw [h2, hv] at h1
        have hwlt := cosetIdx_lt a b w
        by_cases hlt : cosetIdx a b w + (c + 1) < g
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have hmod : (cosetIdx a b w + (c + 1)) % g = cosetIdx a b w + (c + 1) - g := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h1; omega
      obtain ⟨i, hi⟩ := exists_termVert_of_coset a b w hw_coset
      refine ⟨L - i.val, ?_⟩
      have hLa : ((L : ℕ) : ZMod a) = 0 := by
        obtain ⟨B, hB⟩ := Nat.gcd_dvd_right a b
        have h1 : L = a * B := by
          have : a * b = g * (a * B) := by rw [hB]; ring
          rw [show L = a * b / g from rfl, this, Nat.mul_div_cancel_left _ hg_pos]
        rw [h1]; push_cast; simp
      have hLb : ((L : ℕ) : ZMod b) = 0 := by
        obtain ⟨A, hA⟩ := Nat.gcd_dvd_left a b
        have h1 : L = b * A := by
          have : a * b = g * (b * A) := by rw [hA]; ring
          rw [show L = a * b / g from rfl, this, Nat.mul_div_cancel_left _ hg_pos]
        rw [h1]; push_cast; simp
      have hvw : v = termVert a b i.val + (((c + 1 : ℕ) : ZMod a), 0) := by
        rw [hi]; exact (sub_add_cancel v _).symm
      rw [hvw]
      have hiL : i.val ≤ L := le_of_lt i.isLt
      ext
      · change -((i.val + 1 : ℕ) : ZMod a) + ((c + 1 : ℕ) : ZMod a) =
          (c : ZMod a) + ((L - i.val : ℕ) : ZMod a)
        rw [Nat.cast_sub hiL, hLa]; push_cast; ring
      · change (i.val : ZMod b) + 0 = 0 + -((L - i.val : ℕ) : ZMod b)
        rw [Nat.cast_sub hiL, hLb]; ring
    by_cases hex : ∃ v : V2 a b, cosetIdx a b v = c ∧ q0.dir v = false
    · obtain ⟨v1, hv1c, hv1f⟩ := hex
      refine ⟨false, fun v hv => ?_⟩
      obtain ⟨n1, hn1⟩ := hreach_c v1 hv1c
      obtain ⟨n, hn⟩ := hreach_c v hv
      have hLa : ((L : ℕ) : ZMod a) = 0 := by
        obtain ⟨B, hB⟩ := Nat.gcd_dvd_right a b
        have h1 : L = a * B := by
          have : a * b = g * (a * B) := by rw [hB]; ring
          rw [show L = a * b / g from rfl, this, Nat.mul_div_cancel_left _ hg_pos]
        rw [h1]; push_cast; simp
      have hLb : ((L : ℕ) : ZMod b) = 0 := by
        obtain ⟨A, hA⟩ := Nat.gcd_dvd_left a b
        have h1 : L = b * A := by
          have : a * b = g * (b * A) := by rw [hA]; ring
          rw [show L = a * b / g from rfl, this, Nat.mul_div_cancel_left _ hg_pos]
        rw [h1]; push_cast; simp
      have hdiff : v = v1 + (((L - n1 % L + n : ℕ) : ZMod a), -((L - n1 % L + n : ℕ) : ZMod b)) := by
        rw [hn, hn1]
        have h1 : ((n1 % L : ℕ) : ZMod a) = (n1 : ZMod a) := by
          have hdiv := Nat.div_add_mod n1 L
          conv_rhs => rw [← hdiv]
          push_cast; simp [hLa]
        have h2 : ((n1 % L : ℕ) : ZMod b) = (n1 : ZMod b) := by
          have hdiv := Nat.div_add_mod n1 L
          conv_rhs => rw [← hdiv]
          push_cast; simp [hLb]
        have hlt : n1 % L < L := Nat.mod_lt n1 hL_pos
        ext
        · simp only [Prod.fst_add, Nat.cast_add, Nat.cast_sub (le_of_lt hlt), hLa, h1]
          ring
        · simp only [Prod.snd_add, Nat.cast_add, Nat.cast_sub (le_of_lt hlt), hLb, h2]
          ring
      rw [hdiff]
      exact hfalse_iter v1 (L - n1 % L + n) hv1c hv1f
    · refine ⟨true, fun v hv => ?_⟩
      cases hd : q0.dir v
      · exact False.elim (hex ⟨v, hv, hd⟩)
      · rfl
  -- Step 5: Characterize q0.dir on C_{g - 1}
  obtain ⟨tauIdx, htau_eq⟩ := exists_termVert_of_coset a b q0.tau htau_coset
  have htauL : tauIdx.val < L := tauIdx.isLt
  have hterm_lt : ∀ i : ℕ, i < tauIdx.val → q0.dir (termVert a b i) = true := by
    intro i hi
    induction i with
    | zero =>
      by_contra h
      have hf : q0.dir (termVert a b 0) = false := by
        cases hd : q0.dir (termVert a b 0)
        · rfl
        · exact False.elim (h hd)
      have hne0 : termVert a b 0 ≠ q0.tau := by
        rw [← htau_eq]
        intro heq
        have hfin : (⟨0, hL_pos⟩ : Fin L) = tauIdx := termVert_injOn_Fin a b (by omega) (by omega) heq
        have : 0 = tauIdx.val := congrArg Fin.val hfin
        omega
      have hstep0 : q0.stepPerm (termVert a b 0) = q0.stepPerm q0.tau := by
        rw [q0.step_eq, if_neg hne0, hf, q0.step_eq, if_pos rfl, hq0_iota]
        ext <;> simp [termVert, dirVec]
      exact hne0 (q0.stepPerm.injective hstep0)
    | succ i ih =>
      have hi_true := ih (by omega)
      by_contra h
      have hf : q0.dir (termVert a b (i + 1)) = false := by
        cases hd : q0.dir (termVert a b (i + 1))
        · rfl
        · exact False.elim (h hd)
      have hne1 : termVert a b (i + 1) ≠ q0.tau := by
        rw [← htau_eq]
        intro heq
        have hfin : (⟨i + 1, by omega⟩ : Fin L) = tauIdx :=
          termVert_injOn_Fin a b (by omega) (by omega) heq
        have : i + 1 = tauIdx.val := congrArg Fin.val hfin
        omega
      have hne0 : termVert a b i ≠ q0.tau := by
        rw [← htau_eq]
        intro heq
        have hfin : (⟨i, by omega⟩ : Fin L) = tauIdx :=
          termVert_injOn_Fin a b (by omega) (by omega) heq
        have : i = tauIdx.val := congrArg Fin.val hfin
        omega
      have hshift_eq : termVert a b (i + 1) + ((1 : ZMod a), (-1 : ZMod b)) = termVert a b i := by
        rw [termVert_succ]; ext <;> simp
      have hres := hmono (termVert a b (i + 1)) hne1 (by rw [hshift_eq]; exact hne0) hf
      rw [hshift_eq, hi_true] at hres
      exact Bool.noConfusion hres
  have hterm_gt : ∀ i : ℕ, tauIdx.val < i → i < L → q0.dir (termVert a b i) = false := by
    intro i hi hiL
    suffices ∀ k : ℕ, ∀ i : ℕ, L - 1 - i = k → tauIdx.val < i → i < L → q0.dir (termVert a b i) = false from
      this (L - 1 - i) i rfl hi hiL
    intro k
    induction k with
    | zero =>
      intro i hk hi_gt hi_lt
      have hi_eq : i = L - 1 := by omega
      subst hi_eq
      by_contra h
      have ht : q0.dir (termVert a b (L - 1)) = true := by
        cases hd : q0.dir (termVert a b (L - 1))
        · exact False.elim (h hd)
        · rfl
      have hneL : termVert a b (L - 1) ≠ q0.tau := by
        rw [← htau_eq]
        intro heq
        have hfin : (⟨L - 1, by omega⟩ : Fin L) = tauIdx :=
          termVert_injOn_Fin a b (by omega) (by omega) heq
        have : L - 1 = tauIdx.val := congrArg Fin.val hfin
        omega
      have hstepL : q0.stepPerm (termVert a b (L - 1)) = q0.stepPerm q0.tau := by
        rw [q0.step_eq, if_neg hneL, ht, q0.step_eq, if_pos rfl, hq0_iota]
        have hLa : ((L : ℕ) : ZMod a) = 0 := by
          obtain ⟨B, hB⟩ := Nat.gcd_dvd_right a b
          have h1 : L = a * B := by
            have : a * b = g * (a * B) := by rw [hB]; ring
            rw [show L = a * b / g from rfl, this, Nat.mul_div_cancel_left _ hg_pos]
          rw [h1]; push_cast; simp
        have hLb : ((L : ℕ) : ZMod b) = 0 := by
          obtain ⟨A, hA⟩ := Nat.gcd_dvd_left a b
          have h1 : L = b * A := by
            have : a * b = g * (b * A) := by rw [hA]; ring
            rw [show L = a * b / g from rfl, this, Nat.mul_div_cancel_left _ hg_pos]
          rw [h1]; push_cast; simp
        ext
        · simp only [termVert, dirVec, ↓reduceIte, Prod.fst_add, add_zero,
                     show L - 1 + 1 = L by omega, hLa, neg_zero]
        · simp only [termVert, dirVec, ↓reduceIte, Prod.snd_add]
          have hL1 : ((L - 1 : ℕ) : ZMod b) + 1 = ((L : ℕ) : ZMod b) := by
            have : L = (L - 1) + 1 := by omega
            conv_rhs => rw [this]
            push_cast; rfl
          rw [hL1, hLb]
      exact hneL (q0.stepPerm.injective hstepL)
    | succ k ih =>
      intro i hk hi_gt hi_lt
      have hf_next := ih (i + 1) (by omega) (by omega) (by omega)
      have hne1 : termVert a b (i + 1) ≠ q0.tau := by
        rw [← htau_eq]
        intro heq
        have hfin : (⟨i + 1, by omega⟩ : Fin L) = tauIdx :=
          termVert_injOn_Fin a b (by omega) (by omega) heq
        have : i + 1 = tauIdx.val := congrArg Fin.val hfin
        omega
      have hne0 : termVert a b i ≠ q0.tau := by
        rw [← htau_eq]
        intro heq
        have hfin : (⟨i, by omega⟩ : Fin L) = tauIdx :=
          termVert_injOn_Fin a b (by omega) (by omega) heq
        have : i = tauIdx.val := congrArg Fin.val hfin
        omega
      have hshift_eq : termVert a b (i + 1) + ((1 : ZMod a), (-1 : ZMod b)) = termVert a b i := by
        rw [termVert_succ]; ext <;> simp
      have hres := hmono (termVert a b (i + 1)) hne1 (by rw [hshift_eq]; exact hne0) hf_next
      rw [hshift_eq] at hres
      exact hres
  -- Step 6: Compute q0.delta2 = t' * L + tauIdx.val, so t' = t0 and tauIdx.val = d0
  choose cdir hcdir using hconst_coset
  set t' := (Finset.range (g - 1)).filter (fun c => ∃ hc : c < g - 1, cdir c hc = true) |>.card
  have ht'_le : t' ≤ g - 1 := by
    calc t' ≤ (Finset.range (g - 1)).card := Finset.card_filter_le _ _
      _ = g - 1 := Finset.card_range _
  have hdelta2_eq : q0.delta2 = t' * L + tauIdx.val := by
    unfold QPath.delta2
    have hsplit : (Finset.univ.filter fun v : V2 a b => v ≠ q0.tau ∧ q0.dir v = true).card =
        ∑ c ∈ Finset.range g,
          (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c ∧ v ≠ q0.tau ∧ q0.dir v = true).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv; exact ⟨cosetIdx a b v, cosetIdx_lt a b v, rfl, hv⟩
        · rintro ⟨_, _, _, hv⟩; exact hv
      · intro c1 _ c2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        exact hne (hv1.1.symm.trans hv2.1)
    rw [hsplit, show g = (g - 1) + 1 by omega, Finset.sum_range_succ]
    have hlast : (Finset.univ.filter fun v : V2 a b =>
        cosetIdx a b v = g - 1 ∧ v ≠ q0.tau ∧ q0.dir v = true).card = tauIdx.val := by
      rw [← Finset.card_range tauIdx.val]
      refine Finset.card_bij (fun v hv => (exists_termVert_of_coset a b v (Finset.mem_filter.mp hv).2.1).choose.val) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        set idx := (exists_termVert_of_coset a b v hv.1).choose
        have hidx : termVert a b idx.val = v := (exists_termVert_of_coset a b v hv.1).choose_spec
        simp only [Finset.mem_range]
        by_contra hge
        have hgt : tauIdx.val < idx.val := by
          have hne : idx.val ≠ tauIdx.val := by
            intro heq
            exact hv.2.1 (by rw [← hidx, heq, htau_eq])
          omega
        have hf := hterm_gt idx.val hgt idx.isLt
        rw [hidx, hv.2.2] at hf
        exact Bool.noConfusion hf
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        have h1 := (exists_termVert_of_coset a b v1 hv1.1).choose_spec
        have h2 := (exists_termVert_of_coset a b v2 hv2.1).choose_spec
        rw [← h1, ← h2, heq]
      · intro i hi
        simp only [Finset.mem_range] at hi
        have hiL : i < L := lt_trans hi tauIdx.isLt
        refine ⟨termVert a b i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨cosetIdx_termVert a b i, ?_, hterm_lt i hi⟩
          rw [← htau_eq]
          intro heq
          have hfin : (⟨i, hiL⟩ : Fin L) = tauIdx :=
            termVert_injOn_Fin a b (by omega) (by omega) heq
          have : i = tauIdx.val := congrArg Fin.val hfin
          omega
        · have hspec := (exists_termVert_of_coset a b (termVert a b i) (cosetIdx_termVert a b i)).choose_spec
          have hfin : (exists_termVert_of_coset a b (termVert a b i) (cosetIdx_termVert a b i)).choose = ⟨i, hiL⟩ :=
            termVert_injOn_Fin a b (by omega) (by omega) hspec
          exact congrArg Fin.val hfin
    have hprev : ∑ c ∈ Finset.range (g - 1),
        (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c ∧ v ≠ q0.tau ∧ q0.dir v = true).card =
        t' * L := by
      have hterm : ∀ c ∈ Finset.range (g - 1),
          (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c ∧ v ≠ q0.tau ∧ q0.dir v = true).card =
          if (∃ hc : c < g - 1, cdir c hc = true) then L else 0 := by
        intro c hc
        have hclt : c < g - 1 := Finset.mem_range.mp hc
        by_cases hct : cdir c hclt = true
        · rw [if_pos ⟨hclt, hct⟩]
          have hset : (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c ∧ v ≠ q0.tau ∧ q0.dir v = true) =
              (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.1
            · intro hv
              refine ⟨hv, fun h => by rw [h, htau_coset] at hv; omega, ?_⟩
              rw [hcdir c hclt v hv, hct]
          rw [hset, card_coset a b c (by omega)]
        · rw [if_neg (fun ⟨_, h⟩ => hct h)]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hv
          have := hcdir c hclt v hv.1
          rw [hv.2.2] at this
          exact hct this.symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul]
    rw [hprev, hlast]
  have ht'_eq : t' = t0 := by
    have : q.delta2 = t' * L + tauIdx.val := hq0_delta2.symm.trans hdelta2_eq
    change t' = q.delta2 / L
    rw [this, Nat.mul_comm t' L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt tauIdx.isLt, add_zero]
  have hd0_eq : tauIdx.val = d0 := by
    have : q.delta2 = t' * L + tauIdx.val := hq0_delta2.symm.trans hdelta2_eq
    change tauIdx.val = q.delta2 % L
    rw [this, Nat.mul_comm t' L, Nat.mul_add_mod, Nat.mod_eq_of_lt tauIdx.isLt]
  -- Step 7: Apply isSingleCycle_of_first_return with emb i = termVert a b i.val
  let emb : Fin L → V2 a b := fun i => termVert a b i.val
  have hreach : ∀ v : V2 a b, ∃ m : ℕ, ∃ i : Fin L, (q0.stepPerm^[m]) v = emb i := by
    intro v
    have hiter_coset : ∀ m : ℕ, cosetIdx a b ((q0.stepPerm^[m]) v) = (cosetIdx a b v + m) % g := by
      intro m
      induction m with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.add_zero]
        exact (Nat.mod_eq_of_lt (cosetIdx_lt a b v)).symm
      | succ m ih =>
        rw [Function.iterate_succ_apply', hstep_coset, ih, Nat.mod_add_mod, Nat.add_assoc]
    have hvlt := cosetIdx_lt a b v
    have hcos : cosetIdx a b ((q0.stepPerm^[g - 1 - cosetIdx a b v]) v) = g - 1 := by
      rw [hiter_coset, show cosetIdx a b v + (g - 1 - cosetIdx a b v) = g - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
    obtain ⟨i, hi⟩ := exists_termVert_of_coset a b _ hcos
    exact ⟨g - 1 - cosetIdx a b v, i, hi.symm⟩
  have hret : ∀ i : Fin L, ∃ k : ℕ,
      (q0.stepPerm^[k]) (emb i) = emb (phiPerm L ((t0 + (L - α)) % L) d0 hd0 i) := by
    intro i
    refine ⟨g, ?_⟩
    set g0 := if i.val < d0 then i.val + 1 else if i.val = d0 then 0 else i.val
    have hstep1 : q0.stepPerm (emb i) = (-(g0 : ZMod a), (g0 : ZMod b)) := by
      change q0.stepPerm (termVert a b i.val) = _
      rw [q0.step_eq]
      by_cases h1 : i.val < d0
      · have hne : termVert a b i.val ≠ q0.tau := by
          rw [← htau_eq]
          intro heq
          have hfin : i = tauIdx := termVert_injOn_Fin a b (by omega) (by omega) heq
          omega
        rw [if_neg hne, hterm_lt i.val (by omega)]
        simp only [g0, if_pos h1, termVert, dirVec, ↓reduceIte]
        ext <;> simp
      · by_cases h2 : i.val = d0
        · have heq : termVert a b i.val = q0.tau := by
            rw [← htau_eq, h2, ← hd0_eq]
          rw [if_pos heq, hq0_iota]
          simp [g0, if_neg h1, if_pos h2]
        · have hne : termVert a b i.val ≠ q0.tau := by
            rw [← htau_eq]
            intro heq
            have hfin : i = tauIdx := termVert_injOn_Fin a b (by omega) (by omega) heq
            omega
          rw [if_neg hne, hterm_gt i.val (by omega) i.isLt]
          simp only [g0, if_neg h1, if_neg h2, termVert, dirVec, Bool.false_eq_true, ↓reduceIte]
          ext
          · simp only [Prod.fst_add, Nat.cast_add, Nat.cast_one]; ring
          · simp only [Prod.snd_add, add_zero]
    have hsteps : ∀ m ≤ g - 1,
        (q0.stepPerm^[m + 1]) (emb i) =
          (-(g0 : ZMod a) + (((m - ((Finset.range m).filter fun c => ∃ hc : c < g - 1, cdir c hc = true).card : ℕ) : ZMod a)),
           (g0 : ZMod b) + (((((Finset.range m).filter fun c => ∃ hc : c < g - 1, cdir c hc = true).card : ℕ) : ZMod b))) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.zero_add, Function.iterate_one, Finset.range_zero, Finset.filter_empty,
                   Finset.card_empty, Nat.sub_zero, Nat.cast_zero, add_zero]
        exact hstep1
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        rw [Function.iterate_succ_apply']
        set u := (q0.stepPerm^[m + 1]) (emb i)
        have hu_coset : cosetIdx a b u = m := by
          have hiter_c : ∀ k : ℕ, cosetIdx a b ((q0.stepPerm^[k]) (emb i)) = (g - 1 + k) % g := by
            intro k
            induction k with
            | zero =>
              simp only [Function.iterate_zero, id_eq, Nat.add_zero]
              rw [cosetIdx_termVert, Nat.mod_eq_of_lt (by omega)]
            | succ k ihk =>
              rw [Function.iterate_succ_apply', hstep_coset, ihk, Nat.mod_add_mod, Nat.add_assoc]
          rw [hiter_c (m + 1), show g - 1 + (m + 1) = g + m by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
        have hu_ne : u ≠ q0.tau := by
          intro h; rw [h, htau_coset] at hu_coset; omega
        rw [q0.step_eq, if_neg hu_ne, hcdir m (by omega) u hu_coset, ihm]
        have hcard_le : ((Finset.range m).filter fun c => ∃ hc : c < g - 1, cdir c hc = true).card ≤ m := by
          calc _ ≤ (Finset.range m).card := Finset.card_filter_le _ _
            _ = m := Finset.card_range m
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hcm : cdir m (by omega) = true
        · rw [if_pos ⟨by omega, hcm⟩, Finset.card_insert_of_notMem (by simp), hcm]
          ext
          · simp only [dirVec, ↓reduceIte, Prod.fst_add, add_zero]
            congr 1; congr 1; omega
          · simp only [dirVec, ↓reduceIte, Prod.snd_add, Nat.cast_add, Nat.cast_one]
            ring
        · rw [if_neg (fun ⟨_, h⟩ => hcm h)]
          have hcf : cdir m (by omega) = false := by
            cases hc : cdir m (by omega)
            · rfl
            · exact False.elim (hcm hc)
          rw [hcf]
          ext
          · simp only [dirVec, Bool.false_eq_true, ↓reduceIte, Prod.fst_add]
            rw [show m + 1 - ((Finset.range m).filter fun c => ∃ hc : c < g - 1, cdir c hc = true).card =
                (m - ((Finset.range m).filter fun c => ∃ hc : c < g - 1, cdir c hc = true).card) + 1 by omega]
            push_cast; ring
          · simp only [dirVec, Bool.false_eq_true, ↓reduceIte, Prod.snd_add, add_zero]
    have hg_eq : (g - 1) + 1 = g := by omega
    have hfinal := hsteps (g - 1) le_rfl
    rw [hg_eq] at hfinal
    rw [hfinal]
    change _ = termVert a b (phiPerm L ((t0 + (L - α)) % L) d0 hd0 i).val
    rw [phiPerm_val, termVert_mod_L a b _ (by omega) (by omega)]
    have hLa : ((L : ℕ) : ZMod a) = 0 := by
      obtain ⟨B, hB⟩ := Nat.gcd_dvd_right a b
      have h1 : L = a * B := by
        have : a * b = g * (a * B) := by rw [hB]; ring
        rw [show L = a * b / g from rfl, this, Nat.mul_div_cancel_left _ hg_pos]
      rw [h1]; push_cast; simp
    have hLb : ((L : ℕ) : ZMod b) = 0 := by
      obtain ⟨A, hA⟩ := Nat.gcd_dvd_left a b
      have h1 : L = b * A := by
        have : a * b = g * (b * A) := by rw [hA]; ring
        rw [show L = a * b / g from rfl, this, Nat.mul_div_cancel_left _ hg_pos]
      rw [h1]; push_cast; simp
    have hαb : ((α : ℕ) : ZMod b) = 0 := by
      obtain ⟨k, hk⟩ := hα_b
      rw [hk]; push_cast; simp
    have hmod_a : (((t0 + (L - α)) % L : ℕ) : ZMod a) = ((t0 + (L - α) : ℕ) : ZMod a) := by
      have hdiv := Nat.div_add_mod (t0 + (L - α)) L
      conv_rhs => rw [← hdiv]
      push_cast; simp [hLa]
    have hmod_b : (((t0 + (L - α)) % L : ℕ) : ZMod b) = ((t0 + (L - α) : ℕ) : ZMod b) := by
      have hdiv := Nat.div_add_mod (t0 + (L - α)) L
      conv_rhs => rw [← hdiv]
      push_cast; simp [hLb]
    ext
    · change -(g0 : ZMod a) + ((g - 1 - t' : ℕ) : ZMod a) =
        -((g0 + ((t0 + (L - α)) % L) + 1 : ℕ) : ZMod a)
      rw [Nat.cast_add, Nat.cast_add, hmod_a, Nat.cast_add, Nat.cast_sub (le_of_lt hα_lt),
          hLa, hα_a, Nat.cast_sub ht'_le, Nat.cast_sub (by omega : 1 ≤ g), ht'_eq]
      push_cast; ring
    · change (g0 : ZMod b) + (t' : ZMod b) = ((g0 + ((t0 + (L - α)) % L) : ℕ) : ZMod b)
      rw [Nat.cast_add, hmod_b, Nat.cast_add, Nat.cast_sub (le_of_lt hα_lt), hLb, hαb, ht'_eq]
      ring
  exact isSingleCycle_of_first_return q0.stepPerm _ emb hreach hret hphi
-- Stage B1 part 3: buildH, qpath_remove_two, qpath_pstar, exists_disjoint_qpath

noncomputable def buildH (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (t d : ℕ) (_ht : t < Nat.gcd a b) (hd : d < a * b / Nat.gcd a b) : QPath a b := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  set g := Nat.gcd a b
  set L := a * b / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  let dirFn : V2 a b → Bool := fun v =>
    if hv : cosetIdx a b v = g - 1 then
      decide ((exists_termVert_of_coset a b v hv).choose.val < d)
    else
      decide (cosetIdx a b v < t)
  let tauV : V2 a b := termVert a b d
  let stepFn : V2 a b → V2 a b := fun v =>
    if v = tauV then (0, 0) else v + dirVec (dirFn v)
  have hstep_coset : ∀ v : V2 a b, cosetIdx a b (stepFn v) = (cosetIdx a b v + 1) % g := by
    intro v
    dsimp only [stepFn]
    by_cases hv : v = tauV
    · rw [if_pos hv, hv, cosetIdx_zero, cosetIdx_termVert, show g - 1 + 1 = g by omega, Nat.mod_self]
    · rw [if_neg hv, cosetIdx_add_dirVec]
  have hstep_term : ∀ i : Fin L,
      stepFn (termVert a b i.val) = termVert a b (gammaPerm L d hd i).val + dirVec false := by
    intro i
    have hcos : cosetIdx a b (termVert a b i.val) = g - 1 := cosetIdx_termVert a b i.val
    have hchoose : (exists_termVert_of_coset a b (termVert a b i.val) hcos).choose = i := by
      have hspec := (exists_termVert_of_coset a b (termVert a b i.val) hcos).choose_spec
      exact termVert_injOn_Fin a b (by omega) (by omega) hspec
    have hdir : dirFn (termVert a b i.val) = decide (i.val < d) := by
      simp only [dirFn, dif_pos hcos, hchoose]
    dsimp only [stepFn]
    by_cases h1 : i.val < d
    · have hne : termVert a b i.val ≠ tauV := by
        intro heq
        have hfin : i = ⟨d, hd⟩ := termVert_injOn_Fin a b (by omega) (by omega) heq
        have : i.val = d := congrArg Fin.val hfin
        omega
      rw [if_neg hne, hdir, decide_eq_true h1]
      have hgam : (gammaPerm L d hd i).val = i.val + 1 := by
        simp [gammaPerm, gammaFn, dif_pos h1]
      rw [hgam]
      ext
      · simp only [termVert, dirVec, ↓reduceIte, Bool.false_eq_true, Prod.fst_add, add_zero,
                   Nat.cast_add, Nat.cast_one]
        ring
      · simp only [termVert, dirVec, ↓reduceIte, Bool.false_eq_true, Prod.snd_add, add_zero,
                   Nat.cast_add, Nat.cast_one]
    · by_cases h2 : i.val = d
      · have heq : termVert a b i.val = tauV := by simp [tauV, h2]
        rw [if_pos heq]
        have hgam : (gammaPerm L d hd i).val = 0 := by
          simp [gammaPerm, gammaFn, dif_neg h1, if_pos h2]
        rw [hgam]
        ext <;> simp [termVert, dirVec]
      · have hne : termVert a b i.val ≠ tauV := by
          intro heq
          have hfin : i = ⟨d, hd⟩ := termVert_injOn_Fin a b (by omega) (by omega) heq
          have : i.val = d := congrArg Fin.val hfin
          omega
        rw [if_neg hne, hdir, decide_eq_false h1]
        have hgam : (gammaPerm L d hd i).val = i.val := by
          simp [gammaPerm, gammaFn, dif_neg h1, if_neg h2]
        rw [hgam]
  have hinj : Function.Injective stepFn := by
    intro v1 v2 hEq
    have hcEq : cosetIdx a b v1 = cosetIdx a b v2 := by
      have h1 := congrArg (cosetIdx a b) hEq
      rw [hstep_coset, hstep_coset] at h1
      have hlt1 := cosetIdx_lt a b v1
      have hlt2 := cosetIdx_lt a b v2
      by_cases ha1 : cosetIdx a b v1 + 1 < g <;> by_cases ha2 : cosetIdx a b v2 + 1 < g
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at h1; omega
      · have : cosetIdx a b v2 + 1 = g := by omega
        rw [Nat.mod_eq_of_lt ha1, this, Nat.mod_self] at h1; omega
      · have : cosetIdx a b v1 + 1 = g := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt ha2] at h1; omega
      · omega
    by_cases hlast : cosetIdx a b v1 = g - 1
    · have hlast2 : cosetIdx a b v2 = g - 1 := hcEq ▸ hlast
      obtain ⟨i1, rfl⟩ := exists_termVert_of_coset a b v1 hlast
      obtain ⟨i2, rfl⟩ := exists_termVert_of_coset a b v2 hlast2
      rw [hstep_term, hstep_term] at hEq
      have hterm_eq : termVert a b (gammaPerm L d hd i1).val = termVert a b (gammaPerm L d hd i2).val :=
        add_right_cancel hEq
      have hgam_eq : gammaPerm L d hd i1 = gammaPerm L d hd i2 :=
        termVert_injOn_Fin a b (by omega) (by omega) hterm_eq
      have hi_eq : i1 = i2 := (gammaPerm L d hd).injective hgam_eq
      rw [hi_eq]
    · have hlast2 : cosetIdx a b v2 ≠ g - 1 := fun h => hlast (hcEq.trans h)
      have hne1 : v1 ≠ tauV := fun h => hlast (h ▸ cosetIdx_termVert a b d)
      have hne2 : v2 ≠ tauV := fun h => hlast2 (h ▸ cosetIdx_termVert a b d)
      have hd1 : dirFn v1 = decide (cosetIdx a b v1 < t) := by simp [dirFn, dif_neg hlast]
      have hd2 : dirFn v2 = decide (cosetIdx a b v2 < t) := by simp [dirFn, dif_neg hlast2]
      dsimp only [stepFn] at hEq
      rw [if_neg hne1, if_neg hne2, hd1, hd2, hcEq] at hEq
      exact add_right_cancel hEq
  exact {
    iota := (0, 0)
    tau := tauV
    dir := dirFn
    stepPerm := Equiv.ofBijective stepFn (Finite.injective_iff_bijective.mp hinj)
    step_eq := fun _ => rfl
  }

lemma buildH_delta2 (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (t d : ℕ) (ht : t < Nat.gcd a b) (hd : d < a * b / Nat.gcd a b) :
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    (buildH a b ha hb t d ht hd).delta2 = t * (a * b / Nat.gcd a b) + d := by
  intro _ _
  set g := Nat.gcd a b
  set L := a * b / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  set q := buildH a b ha hb t d ht hd
  unfold QPath.delta2
  have hsplit : (Finset.univ.filter fun v : V2 a b => v ≠ q.tau ∧ q.dir v = true).card =
      ∑ c ∈ Finset.range g,
        (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c ∧ v ≠ q.tau ∧ q.dir v = true).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv; exact ⟨cosetIdx a b v, cosetIdx_lt a b v, rfl, hv⟩
      · rintro ⟨_, _, _, hv⟩; exact hv
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.1.symm.trans hv2.1)
  rw [hsplit, show g = (g - 1) + 1 by omega, Finset.sum_range_succ]
  have hlast : (Finset.univ.filter fun v : V2 a b =>
      cosetIdx a b v = g - 1 ∧ v ≠ q.tau ∧ q.dir v = true).card = d := by
    rw [← Finset.card_range d]
    refine Finset.card_bij (fun v hv => (exists_termVert_of_coset a b v (Finset.mem_filter.mp hv).2.1).choose.val) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hdir : q.dir v = decide ((exists_termVert_of_coset a b v hv.1).choose.val < d) := by
        change (if h : cosetIdx a b v = g - 1 then decide ((exists_termVert_of_coset a b v h).choose.val < d) else _) = _
        rw [dif_pos hv.1]
      rw [hdir, decide_eq_true_eq] at hv
      exact Finset.mem_range.mpr hv.2.2
    · intro v1 hv1 v2 hv2 hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      have h1 := (exists_termVert_of_coset a b v1 hv1.1).choose_spec
      have h2 := (exists_termVert_of_coset a b v2 hv2.1).choose_spec
      rw [← h1, ← h2, hEq]
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hcos : cosetIdx a b (termVert a b i) = g - 1 := cosetIdx_termVert a b i
      have hchoose : (exists_termVert_of_coset a b (termVert a b i) hcos).choose = ⟨i, by omega⟩ :=
        termVert_injOn_Fin a b (by omega) (by omega)
          (exists_termVert_of_coset a b (termVert a b i) hcos).choose_spec
      refine ⟨termVert a b i, ?_, congrArg Fin.val hchoose⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hcos, ?_, ?_⟩
      · intro heq
        have hfin : (⟨i, by omega⟩ : Fin L) = ⟨d, hd⟩ :=
          termVert_injOn_Fin a b (by omega) (by omega) heq
        have : i = d := congrArg Fin.val hfin
        omega
      · change (if h : cosetIdx a b (termVert a b i) = g - 1 then
          decide ((exists_termVert_of_coset a b (termVert a b i) h).choose.val < d) else _) = true
        rw [dif_pos hcos, hchoose, decide_eq_true_eq]
        exact hi
  have hprev : ∑ c ∈ Finset.range (g - 1),
      (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c ∧ v ≠ q.tau ∧ q.dir v = true).card =
      t * L := by
    have hterm : ∀ c ∈ Finset.range (g - 1),
        (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c ∧ v ≠ q.tau ∧ q.dir v = true).card =
        if c < t then L else 0 := by
      intro c hc
      have hclt : c < g - 1 := Finset.mem_range.mp hc
      by_cases hct : c < t
      · rw [if_pos hct]
        have hset : (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c ∧ v ≠ q.tau ∧ q.dir v = true) =
            (Finset.univ.filter fun v : V2 a b => cosetIdx a b v = c) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.1
          · intro hv
            have hne : cosetIdx a b v ≠ g - 1 := by omega
            refine ⟨hv, fun h => hne (h ▸ cosetIdx_termVert a b d), ?_⟩
            have hdir : q.dir v = decide (cosetIdx a b v < t) := by
              change (if hv : cosetIdx a b v = g - 1 then _ else decide (cosetIdx a b v < t)) = _
              rw [dif_neg hne]
            rw [hdir, hv, decide_eq_true_eq]
            exact hct
        rw [hset, card_coset a b c (by omega)]
      · rw [if_neg hct, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hv
        have hne : cosetIdx a b v ≠ g - 1 := by omega
        have hdir : q.dir v = decide (cosetIdx a b v < t) := by
          change (if hv : cosetIdx a b v = g - 1 then _ else decide (cosetIdx a b v < t)) = _
          rw [dif_neg hne]
        rw [hdir, hv.1, decide_eq_true_eq] at hv
        exact hct hv.2.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul]
    congr 1
    have hfilt : (Finset.range (g - 1)).filter (fun c => c < t) = Finset.range t := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range]
  rw [hprev, hlast]

def QPath.ArcDisjoint {a b : ℕ} (q1 q2 : QPath a b) : Prop :=
  ∀ u v : V2 a b, u ≠ q1.tau → v ≠ q2.tau →
    ¬ (u = v ∧ u + dirVec (q1.dir u) = v + dirVec (q2.dir v))

lemma qpath_pred_of_ne_iota {a b : ℕ} (q1 : QPath a b) {w : V2 a b} (hw : w ≠ q1.iota) :
    ∃ u : V2 a b, u ≠ q1.tau ∧ u + dirVec (q1.dir u) = w := by
  refine ⟨q1.stepPerm.symm w, ?_, ?_⟩
  · intro h
    have h1 := congrArg q1.stepPerm h
    rw [Equiv.apply_symm_apply, q1.step_eq, if_pos rfl] at h1
    exact hw h1
  · have hne : q1.stepPerm.symm w ≠ q1.tau := by
      intro h
      have h1 := congrArg q1.stepPerm h
      rw [Equiv.apply_symm_apply, q1.step_eq, if_pos rfl] at h1
      exact hw h1
    have h2 := q1.step_eq (q1.stepPerm.symm w)
    rw [Equiv.apply_symm_apply, if_neg hne] at h2
    exact h2.symm

lemma qpath_dir_pred_iota {a b : ℕ} (_ha : 2 ≤ a) (_hb : 2 ≤ b)
    (q1 : QPath a b) (b_in : Bool) (hne : q1.iota - dirVec b_in ≠ q1.tau) :
    q1.dir (q1.iota - dirVec b_in) = !b_in := by
  set v := q1.iota - dirVec b_in
  have hstep : q1.stepPerm v ≠ q1.iota := by
    intro h
    have h1 : q1.stepPerm v = q1.stepPerm q1.tau := by rw [h, q1.step_eq, if_pos rfl]
    exact hne (q1.stepPerm.injective h1)
  rw [q1.step_eq, if_neg hne] at hstep
  have hd_ne : q1.dir v ≠ b_in := by
    intro hd
    apply hstep
    rw [hd, sub_add_cancel]
  exact (bool_eq_not_iff (q1.dir v) b_in).mpr hd_ne

lemma qpath_remove_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (q1 : QPath a b) (b_out b_in : Bool)
    (hout : q1.tau + dirVec b_out ≠ q1.iota)
    (hin : q1.iota - dirVec b_in ≠ q1.tau) :
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    ∃ q2 : QPath a b, q2.iota ≠ q1.iota ∧ q2.tau ≠ q1.tau ∧
      q1.ArcDisjoint q2 ∧
      q2.delta2 + q1.delta2 + (if b_out then 1 else 0) + (if b_in then 1 else 0) = a * b := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  let iota2 : V2 a b := q1.tau + dirVec b_out
  let tau2 : V2 a b := q1.iota - dirVec b_in
  let dir2 : V2 a b → Bool := fun v => if v = q1.tau then !b_out else !(q1.dir v)
  let stepFn : V2 a b → V2 a b := fun v => if v = tau2 then iota2 else v + dirVec (dir2 v)
  have hno_hit_iota2 : ∀ v : V2 a b, v ≠ tau2 → v + dirVec (dir2 v) ≠ iota2 := by
    intro v hv hEq
    by_cases hvt : v = q1.tau
    · subst hvt
      simp only [dir2, ↓reduceIte, iota2] at hEq
      have hd := dirVec_injective ha hb (add_left_cancel hEq)
      exact bool_not_eq_self b_out hd
    · simp only [dir2, if_neg hvt] at hEq
      obtain ⟨u, hu_ne, hu_eq⟩ := qpath_pred_of_ne_iota q1 hout
      have hdv_ne : (!(q1.dir v)) ≠ b_out := by
        intro h
        rw [h] at hEq
        exact hvt (add_right_cancel hEq)
      have hdu_ne : q1.dir u ≠ b_out := by
        intro h
        rw [h] at hu_eq
        exact hu_ne (add_right_cancel hu_eq)
      have hdv_eq : (!(q1.dir v)) = !b_out := (bool_eq_not_iff _ _).mpr hdv_ne
      have hdu_eq : q1.dir u = !b_out := (bool_eq_not_iff _ _).mpr hdu_ne
      have huv : u = v := by
        have h1 : u + dirVec (q1.dir u) = v + dirVec (q1.dir u) := by
          rw [hu_eq, hdu_eq, ← hdv_eq, hEq]
        exact add_right_cancel h1
      subst huv
      rw [hdu_eq] at hdv_eq
      exact bool_not_eq_self (!b_out) hdv_eq
  have hinj_body : ∀ v1 v2 : V2 a b, v1 ≠ tau2 → v2 ≠ tau2 →
      v1 + dirVec (dir2 v1) = v2 + dirVec (dir2 v2) → v1 = v2 := by
    intro v1 v2 hv1 hv2 hEq
    by_contra hne
    have hd_ne : dir2 v1 ≠ dir2 v2 := by
      intro hd; rw [hd] at hEq; exact hne (add_right_cancel hEq)
    have hd2_eq : dir2 v2 = !(dir2 v1) := (bool_eq_not_iff _ _).mpr hd_ne.symm
    set w := v1 + dirVec (dir2 v1)
    by_cases hw : w = q1.iota
    · have hw2 : v2 + dirVec (dir2 v2) = q1.iota := hEq.symm.trans hw
      by_cases hb1 : dir2 v1 = b_in
      · apply hv1
        dsimp only [tau2]
        rw [← hb1, ← hw, add_sub_cancel_right]
      · have hb2 : dir2 v2 = b_in := by
          have : dir2 v1 = !b_in := (bool_eq_not_iff _ _).mpr hb1
          rw [hd2_eq, this, Bool.not_not]
        apply hv2
        dsimp only [tau2]
        rw [← hb2, ← hw2, add_sub_cancel_right]
    · obtain ⟨u, hu_ne, hu_eq⟩ := qpath_pred_of_ne_iota q1 hw
      by_cases hb1 : q1.dir u = dir2 v1
      · have huv1 : u = v1 := by rw [hb1] at hu_eq; exact add_right_cancel hu_eq
        subst huv1
        have : dir2 u = !(q1.dir u) := by simp [dir2, if_neg hu_ne]
        rw [this] at hb1
        exact bool_not_eq_self (q1.dir u) hb1.symm
      · have hb2 : q1.dir u = dir2 v2 := by
          have : q1.dir u = !(dir2 v1) := (bool_eq_not_iff _ _).mpr hb1
          rw [this, ← hd2_eq]
        have huv2 : u = v2 := by rw [hb2] at hu_eq; exact add_right_cancel (hu_eq.trans hEq)
        subst huv2
        have : dir2 u = !(q1.dir u) := by simp [dir2, if_neg hu_ne]
        rw [this] at hb2
        exact bool_not_eq_self (q1.dir u) hb2.symm
  have hinj : Function.Injective stepFn := by
    intro v1 v2 hEq
    dsimp only [stepFn] at hEq
    by_cases h1 : v1 = tau2 <;> by_cases h2 : v2 = tau2
    · exact h1.trans h2.symm
    · rw [if_pos h1, if_neg h2] at hEq
      exact False.elim (hno_hit_iota2 v2 h2 hEq.symm)
    · rw [if_neg h1, if_pos h2] at hEq
      exact False.elim (hno_hit_iota2 v1 h1 hEq)
    · rw [if_neg h1, if_neg h2] at hEq
      exact hinj_body v1 v2 h1 h2 hEq
  let q2 : QPath a b := {
    iota := iota2
    tau := tau2
    dir := dir2
    stepPerm := Equiv.ofBijective stepFn (Finite.injective_iff_bijective.mp hinj)
    step_eq := fun _ => rfl
  }
  refine ⟨q2, hout, hin, ?_, ?_⟩
  · intro u v hu hv hpair
    obtain ⟨rfl, hstep⟩ := hpair
    have hd2 : q2.dir u = !(q1.dir u) := by simp [q2, dir2, if_neg hu]
    rw [hd2] at hstep
    exact bool_not_eq_self (q1.dir u) (dirVec_injective ha hb (add_left_cancel hstep)).symm
  · have hdir2_tau2 : dir2 tau2 = b_in := by
      dsimp only [dir2, tau2]
      rw [if_neg hin, qpath_dir_pred_iota ha hb q1 b_in hin, Bool.not_not]
    have hcard_univ : (Finset.univ : Finset (V2 a b)).card = a * b := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
    have hpart1 : (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ q1.dir v = true).card +
        (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ !(q1.dir v) = true).card = a * b - 1 := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ q1.dir v = true) ∪
            (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ !(q1.dir v) = true) =
            Finset.univ.erase q1.tau := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          cases q1.dir v <;> simp
        rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        rw [hv1.2] at hv2
        exact Bool.noConfusion hv2.2
    have htotal_dir2 : (Finset.univ.filter fun v : V2 a b => dir2 v = true).card =
        (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ !(q1.dir v) = true).card +
          (if b_out then 0 else 1) := by
      have hsplit : (Finset.univ.filter fun v : V2 a b => dir2 v = true) =
          (if (!b_out) = true then {q1.tau} else ∅) ∪
            (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ !(q1.dir v) = true) := by
        ext v
        by_cases hvt : v = q1.tau
        · subst hvt
          cases b_out <;> simp [dir2]
        · cases b_out <;> simp [dir2, hvt]
      rw [hsplit, Finset.card_union_of_disjoint]
      · cases b_out <;> simp [add_comm]
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv2
        cases b_out
        · simp only [Bool.not_false, ↓reduceIte, Finset.mem_singleton] at hv1
          exact hv2.1 hv1
        · simp at hv1
    have hq2_split : (Finset.univ.filter fun v : V2 a b => dir2 v = true).card =
        q2.delta2 + (if b_in then 1 else 0) := by
      have hsplit : (Finset.univ.filter fun v : V2 a b => dir2 v = true) =
          (if b_in then {tau2} else ∅) ∪
            (Finset.univ.filter fun v : V2 a b => v ≠ tau2 ∧ dir2 v = true) := by
        ext v
        by_cases hvt : v = tau2
        · subst hvt
          cases b_in <;> simp [hdir2_tau2]
        · cases b_in <;> simp [hvt]
      rw [hsplit, Finset.card_union_of_disjoint]
      · change _ = q2.delta2 + _
        unfold QPath.delta2
        cases b_in <;> simp [q2, add_comm]
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv2
        cases b_in
        · simp at hv1
        · simp only [↓reduceIte, Finset.mem_singleton] at hv1
          exact hv2.1 hv1
    have hab_pos : 1 ≤ a * b := by nlinarith
    change q2.delta2 + (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ q1.dir v = true).card +
      (if b_out then 1 else 0) + (if b_in then 1 else 0) = a * b
    cases b_out <;> cases b_in <;> simp only [↓reduceIte, Bool.false_eq_true] at htotal_dir2 hq2_split ⊢ <;> omega

lemma qpath_pstar {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (q1 : QPath a b) (b0 : Bool) (h0 : q1.iota = q1.tau + dirVec b0)
    (b_del : Bool)
    (hcnt : have : NeZero a := ⟨by omega⟩
      have : NeZero b := ⟨by omega⟩
      (b_del = false → (b0 = false → 1 ≤ q1.delta2) ∧ (b0 = true → 2 ≤ q1.delta2)) ∧
      (b_del = true → (b0 = true → q1.delta2 + 2 ≤ a * b) ∧ (b0 = false → q1.delta2 + 3 ≤ a * b))) :
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    ∃ q2 : QPath a b, q2.iota ≠ q1.iota ∧ q2.tau ≠ q1.tau ∧
      q1.ArcDisjoint q2 ∧
      q2.delta2 + q1.delta2 + (if b0 then 1 else 0) + (if b_del then 1 else 0) = a * b := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  let dStar : V2 a b → Bool := fun v => if v = q1.tau then !b0 else !(q1.dir v)
  let fStar : V2 a b → V2 a b := fun v => v + dirVec (dStar v)
  have hinj : Function.Injective fStar := by
    intro v1 v2 hEq
    by_contra hne
    have hd_ne : dStar v1 ≠ dStar v2 := by
      intro hd; dsimp only [fStar] at hEq; rw [hd] at hEq; exact hne (add_right_cancel hEq)
    have hd2_eq : dStar v2 = !(dStar v1) := (bool_eq_not_iff _ _).mpr hd_ne.symm
    set w := v1 + dirVec (dStar v1)
    by_cases hw : w = q1.iota
    · have hw2 : v2 + dirVec (dStar v2) = q1.iota := hEq.symm.trans hw
      by_cases hb1 : dStar v1 = b0
      · have hv1t : v1 = q1.tau := by
          have h1 : v1 + dirVec (dStar v1) = q1.tau + dirVec b0 := hw.trans h0
          rw [hb1] at h1; exact add_right_cancel h1
        subst hv1t
        simp only [dStar, ↓reduceIte] at hb1
        exact bool_not_eq_self b0 hb1
      · have hb2 : dStar v2 = b0 := by
          have : dStar v1 = !b0 := (bool_eq_not_iff _ _).mpr hb1
          rw [hd2_eq, this, Bool.not_not]
        have hv2t : v2 = q1.tau := by
          have h1 : v2 + dirVec (dStar v2) = q1.tau + dirVec b0 := hw2.trans h0
          rw [hb2] at h1; exact add_right_cancel h1
        subst hv2t
        simp only [dStar, ↓reduceIte] at hb2
        exact bool_not_eq_self b0 hb2
    · obtain ⟨u, hu_ne, hu_eq⟩ := qpath_pred_of_ne_iota q1 hw
      by_cases hb1 : q1.dir u = dStar v1
      · have huv1 : u = v1 := by rw [hb1] at hu_eq; exact add_right_cancel hu_eq
        subst huv1
        have : dStar u = !(q1.dir u) := by simp [dStar, if_neg hu_ne]
        rw [this] at hb1
        exact bool_not_eq_self (q1.dir u) hb1.symm
      · have hb2 : q1.dir u = dStar v2 := by
          have : q1.dir u = !(dStar v1) := (bool_eq_not_iff _ _).mpr hb1
          rw [this, ← hd2_eq]
        have huv2 : u = v2 := by rw [hb2] at hu_eq; exact add_right_cancel (hu_eq.trans hEq)
        subst huv2
        have : dStar u = !(q1.dir u) := by simp [dStar, if_neg hu_ne]
        rw [this] at hb2
        exact bool_not_eq_self (q1.dir u) hb2.symm
  let pStar : Equiv.Perm (V2 a b) := Equiv.ofBijective fStar (Finite.injective_iff_bijective.mp hinj)
  have hcard_univ : (Finset.univ : Finset (V2 a b)).card = a * b := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
  have hpart1 : (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ q1.dir v = true).card +
      (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ !(q1.dir v) = true).card = a * b - 1 := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ q1.dir v = true) ∪
          (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ !(q1.dir v) = true) =
          Finset.univ.erase q1.tau := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        cases q1.dir v <;> simp
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      rw [hv1.2] at hv2
      exact Bool.noConfusion hv2.2
  have htotal_true : (Finset.univ.filter fun v : V2 a b => dStar v = true).card +
      q1.delta2 + (if b0 then 1 else 0) = a * b := by
    have hsplit : (Finset.univ.filter fun v : V2 a b => dStar v = true) =
        (if (!b0) = true then {q1.tau} else ∅) ∪
          (Finset.univ.filter fun v : V2 a b => v ≠ q1.tau ∧ !(q1.dir v) = true) := by
      ext v
      by_cases hvt : v = q1.tau
      · subst hvt; cases b0 <;> simp [dStar]
      · cases b0 <;> simp [dStar, hvt]
    rw [hsplit, Finset.card_union_of_disjoint]
    · unfold QPath.delta2
      have hab_pos : 1 ≤ a * b := by nlinarith
      cases b0 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
                              Finset.card_singleton, Finset.card_empty] <;> omega
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv2
      cases b0
      · simp only [Bool.not_false, ↓reduceIte, Finset.mem_singleton] at hv1
        exact hv2.1 hv1
      · simp at hv1
  have htotal_false : (Finset.univ.filter fun v : V2 a b => dStar v = false).card =
      a * b - (Finset.univ.filter fun v : V2 a b => dStar v = true).card := by
    have hsum : (Finset.univ.filter fun v : V2 a b => dStar v = true).card +
        (Finset.univ.filter fun v : V2 a b => dStar v = false).card = a * b := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : (Finset.univ.filter fun v : V2 a b => dStar v = true) ∪
            (Finset.univ.filter fun v : V2 a b => dStar v = false) = Finset.univ := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases dStar v <;> simp
        rw [hunion, hcard_univ]
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        rw [hv1] at hv2; exact Bool.noConfusion hv2
    omega
  have hpred_iota_eq : pStar.symm q1.iota = q1.iota - dirVec (!b0) := by
    apply pStar.injective
    rw [Equiv.apply_symm_apply]
    set v := q1.iota - dirVec (!b0)
    have hne : v ≠ q1.tau := by
      intro h
      have h1 : q1.tau + dirVec (!b0) = q1.iota := by rw [← h, sub_add_cancel]
      rw [h0] at h1
      exact bool_not_eq_self b0 (dirVec_injective ha hb (add_left_cancel h1))
    have hdv : q1.dir v = b0 := by
      have := qpath_dir_pred_iota ha hb q1 (!b0) hne
      simpa using this
    change q1.iota = v + dirVec (dStar v)
    simp only [dStar, if_neg hne, hdv]
    exact (sub_add_cancel q1.iota _).symm
  have hdStar_pred : dStar (pStar.symm q1.iota) = !b0 := by
    rw [hpred_iota_eq]
    set v := q1.iota - dirVec (!b0)
    have hne : v ≠ q1.tau := by
      intro h
      have h1 : q1.tau + dirVec (!b0) = q1.iota := by rw [← h, sub_add_cancel]
      rw [h0] at h1
      exact bool_not_eq_self b0 (dirVec_injective ha hb (add_left_cancel h1))
    have hdv : q1.dir v = b0 := by
      have := qpath_dir_pred_iota ha hb q1 (!b0) hne
      simpa using this
    simp only [dStar, if_neg hne, hdv]
  have hex_u : ∃ u : V2 a b, dStar u = b_del ∧ u ≠ q1.tau ∧ u ≠ pStar.symm q1.iota := by
    set S := Finset.univ.filter fun v : V2 a b => dStar v = b_del
    set bad : Finset (V2 a b) := {q1.tau, pStar.symm q1.iota}
    have hbad_card : (S ∩ bad).card < S.card := by
      by_cases hsame : b_del = !b0
      · have hle2 : (S ∩ bad).card ≤ 2 := by
          calc (S ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
            _ ≤ 2 := Finset.card_le_two
        have hS3 : 3 ≤ S.card := by
          cases b_del <;> cases b0
          · exact Bool.noConfusion hsame
          · have h2 := (hcnt.1 rfl).2 rfl
            simp only [S, ↓reduceIte] at htotal_true htotal_false ⊢
            omega
          · have h2 := (hcnt.2 rfl).2 rfl
            simp only [S, Bool.false_eq_true, ↓reduceIte] at htotal_true ⊢
            omega
          · exact Bool.noConfusion hsame
        omega
      · have hinter : S ∩ bad = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨hvS, hvB⟩ := Finset.mem_inter.mp hv
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
          simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hvB
          rcases hvB with rfl | rfl
          · simp only [dStar, ↓reduceIte] at hvS
            exact hsame hvS.symm
          · rw [hdStar_pred] at hvS
            exact hsame hvS.symm
        rw [hinter, Finset.card_empty]
        cases b_del <;> cases b0
        · have h1 := (hcnt.1 rfl).1 rfl
          simp only [S, Bool.false_eq_true, ↓reduceIte] at htotal_true htotal_false ⊢
          omega
        · exact False.elim (hsame rfl)
        · exact False.elim (hsame rfl)
        · have h1 := (hcnt.2 rfl).1 rfl
          simp only [S, ↓reduceIte] at htotal_true ⊢
          omega
    have hsub : (S \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub2 : S ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have : S ∩ bad = S := Finset.inter_eq_left.mpr hsub2
      rw [this] at hbad_card
      exact lt_irrefl _ hbad_card
    obtain ⟨u, hu⟩ := hsub
    obtain ⟨huS, huB⟩ := Finset.mem_sdiff.mp hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
    simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at huB
    exact ⟨u, huS, huB.1, huB.2⟩
  obtain ⟨u, hu_dir, hu_ne_tau, hu_ne_pred⟩ := hex_u
  have hpStar_ne : pStar u ≠ q1.iota := fun h => hu_ne_pred (pStar.injective (by rw [h, Equiv.apply_symm_apply]))
  let q2 : QPath a b := {
    iota := pStar u
    tau := u
    dir := dStar
    stepPerm := pStar
    step_eq := fun v => by
      by_cases hv : v = u
      · subst hv; simp
      · rw [if_neg hv]; rfl
  }
  refine ⟨q2, hpStar_ne, hu_ne_tau, ?_, ?_⟩
  · intro x y hx hy hpair
    obtain ⟨rfl, hstep⟩ := hpair
    have hd : q2.dir x = !(q1.dir x) := by simp [q2, dStar, if_neg hx]
    rw [hd] at hstep
    exact bool_not_eq_self (q1.dir x) (dirVec_injective ha hb (add_left_cancel hstep)).symm
  · have hq2_split : (Finset.univ.filter fun v : V2 a b => dStar v = true).card =
        q2.delta2 + (if b_del then 1 else 0) := by
      have hsplit : (Finset.univ.filter fun v : V2 a b => dStar v = true) =
          (if b_del then {u} else ∅) ∪
            (Finset.univ.filter fun v : V2 a b => v ≠ u ∧ dStar v = true) := by
        ext v
        by_cases hvu : v = u
        · subst hvu; cases b_del <;> simp [hu_dir]
        · cases b_del <;> simp [hvu]
      rw [hsplit, Finset.card_union_of_disjoint]
      · unfold QPath.delta2
        cases b_del <;> simp [q2, add_comm]
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv2
        cases b_del
        · simp at hv1
        · simp only [↓reduceIte, Finset.mem_singleton] at hv1
          exact hv2.1 hv1
    omega

lemma exists_disjoint_qpath {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (q1 : QPath a b) (k2 : ℕ) :
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    (k2 + q1.delta2 = a * b - 2 ∨ k2 + q1.delta2 = a * b - 1 ∨ k2 + q1.delta2 = a * b) →
    ((2 ≤ q1.delta2 ∧ q1.delta2 + 3 ≤ a * b) ∨
     (k2 + q1.delta2 = a * b - 2 ∧ q1.delta2 + 2 ≤ a * b)) →
    ∃ q2 : QPath a b, q2.delta2 = k2 ∧ q2.iota ≠ q1.iota ∧ q2.tau ≠ q1.tau ∧ q1.ArcDisjoint q2 := by
  intro _ _ hsum hcond
  have hab4 : 4 ≤ a * b := by nlinarith
  by_cases h0f : q1.iota = q1.tau + dirVec false
  · -- b0 = false
    rcases hsum with h2 | h1 | h0
    · -- k2 + q1.delta2 = ab - 2: use qpath_remove_two with b_out = true, b_in = true
      have hout : q1.tau + dirVec true ≠ q1.iota := by
        rw [h0f]; intro h; exact Bool.noConfusion (dirVec_injective ha hb (add_left_cancel h))
      have hin : q1.iota - dirVec true ≠ q1.tau := by
        intro h; exact hout (eq_add_of_sub_eq h).symm
      obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_remove_two ha hb q1 true true hout hin
      exact ⟨q2, by simp only [↓reduceIte] at hdel; omega, hi, ht, hd⟩
    · -- k2 + q1.delta2 = ab - 1: use qpath_pstar with b0 = false, b_del = true
      have hcond1 : 2 ≤ q1.delta2 ∧ q1.delta2 + 3 ≤ a * b := by
        rcases hcond with h | h
        · exact h
        · omega
      obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_pstar ha hb q1 false h0f true
        ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun h => Bool.noConfusion h, fun _ => hcond1.2⟩⟩
      exact ⟨q2, by simp only [↓reduceIte, Bool.false_eq_true] at hdel; omega, hi, ht, hd⟩
    · -- k2 + q1.delta2 = ab: use qpath_pstar with b0 = false, b_del = false
      have hcond1 : 2 ≤ q1.delta2 ∧ q1.delta2 + 3 ≤ a * b := by
        rcases hcond with h | h
        · exact h
        · omega
      obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_pstar ha hb q1 false h0f false
        ⟨fun _ => ⟨fun _ => by omega, fun h => Bool.noConfusion h⟩, fun h => Bool.noConfusion h⟩
      exact ⟨q2, by simp only [↓reduceIte, Bool.false_eq_true] at hdel; omega, hi, ht, hd⟩
  · by_cases h0t : q1.iota = q1.tau + dirVec true
    · -- b0 = true
      rcases hsum with h2 | h1 | h0
      · -- k2 + q1.delta2 = ab - 2: use qpath_pstar with b0 = true, b_del = true
        have hle2 : q1.delta2 + 2 ≤ a * b := by
          rcases hcond with h | h
          · omega
          · exact h.2
        obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_pstar ha hb q1 true h0t true
          ⟨fun h => Bool.noConfusion h, fun _ => ⟨fun _ => hle2, fun h => Bool.noConfusion h⟩⟩
        exact ⟨q2, by simp only [↓reduceIte] at hdel; omega, hi, ht, hd⟩
      · -- k2 + q1.delta2 = ab - 1: use qpath_pstar with b0 = true, b_del = false
        have hcond1 : 2 ≤ q1.delta2 ∧ q1.delta2 + 3 ≤ a * b := by
          rcases hcond with h | h
          · exact h
          · omega
        obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_pstar ha hb q1 true h0t false
          ⟨fun _ => ⟨fun h => Bool.noConfusion h, fun _ => hcond1.1⟩, fun h => Bool.noConfusion h⟩
        exact ⟨q2, by simp only [↓reduceIte, Bool.false_eq_true] at hdel; omega, hi, ht, hd⟩
      · -- k2 + q1.delta2 = ab: use qpath_remove_two with b_out = false, b_in = false
        have hout : q1.tau + dirVec false ≠ q1.iota := fun h => h0f h.symm
        have hin : q1.iota - dirVec false ≠ q1.tau := fun h => h0f (eq_add_of_sub_eq h)
        obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_remove_two ha hb q1 false false hout hin
        exact ⟨q2, by simp only [Bool.false_eq_true, ↓reduceIte] at hdel; omega, hi, ht, hd⟩
    · -- Neither b0 = false nor b0 = true: qpath_remove_two works for ALL b_out, b_in!
      have hout : ∀ d : Bool, q1.tau + dirVec d ≠ q1.iota := by
        intro d; cases d
        · exact fun h => h0f h.symm
        · exact fun h => h0t h.symm
      have hin : ∀ d : Bool, q1.iota - dirVec d ≠ q1.tau := by
        intro d h; exact hout d (eq_add_of_sub_eq h).symm
      rcases hsum with h2 | h1 | h0
      · obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_remove_two ha hb q1 true true (hout true) (hin true)
        exact ⟨q2, by simp only [↓reduceIte] at hdel; omega, hi, ht, hd⟩
      · obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_remove_two ha hb q1 true false (hout true) (hin false)
        exact ⟨q2, by simp only [↓reduceIte, Bool.false_eq_true] at hdel; omega, hi, ht, hd⟩
      · obtain ⟨q2, hi, ht, hd, hdel⟩ := qpath_remove_two ha hb q1 false false (hout false) (hin false)
        exact ⟨q2, by simp only [↓reduceIte, Bool.false_eq_true] at hdel; omega, hi, ht, hd⟩
-- Stage B2: toHamPath2D, 3-case 2D assembly, laminate_3d, swap_ab_3d, OMA.solution

noncomputable def toHamPath2D {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (q : QPath a b) (hcyc : IsSingleCycle q.stepPerm) :
    { P : Fin (a * b) ≃ V2 a b //
      P ⟨0, Nat.mul_pos (by omega) (by omega)⟩ = q.iota ∧
      P ⟨a * b - 1, by have : 0 < a * b := Nat.mul_pos (by omega) (by omega); omega⟩ = q.tau ∧
      ∀ i j : Fin (a * b), j.val = i.val + 1 →
        P j = P i + dirVec (q.dir (P i)) ∧ P i ≠ q.tau } := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  let f : Fin (a * b) → V2 a b := fun k => (q.stepPerm^[k.val]) q.iota
  have hinj : Function.Injective f := by
    intro i j hEq
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hEq.symm (Ne.symm hne) (by omega)
    set p := j.val - i.val
    have hp_pos : 0 < p := by omega
    have hp_lt : p < a * b := by omega
    have hper : (q.stepPerm^[p]) q.iota = q.iota := by
      have h1 : (q.stepPerm^[i.val]) ((q.stepPerm^[p]) q.iota) = (q.stepPerm^[i.val]) q.iota := by
        rw [← Function.iterate_add_apply, show i.val + p = j.val by omega]
        exact hEq.symm
      exact (q.stepPerm.injective.iterate i.val) h1
    have hmod : ∀ n : ℕ, (q.stepPerm^[n]) q.iota = (q.stepPerm^[n % p]) q.iota := by
      intro n
      have hdiv := Nat.div_add_mod n p
      have hmul : ∀ m : ℕ, (q.stepPerm^[m * p]) q.iota = q.iota := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
      conv_lhs => rw [← hdiv, Nat.mul_comm p, Nat.add_comm, Function.iterate_add_apply, hmul]
    have hsurj : Function.Surjective (fun k : Fin p => (q.stepPerm^[k.val]) q.iota) := by
      intro v
      obtain ⟨n, hn⟩ := hcyc q.iota v
      refine ⟨⟨n % p, Nat.mod_lt n hp_pos⟩, ?_⟩
      dsimp only
      rw [← hmod n, hn]
    have hcard : Fintype.card (V2 a b) ≤ Fintype.card (Fin p) :=
      Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin] at hcard
    omega
  have hbij : Function.Bijective f := by
    have hcard : Fintype.card (Fin (a * b)) = Fintype.card (V2 a b) := by
      rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, ZMod.card]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  let P : Fin (a * b) ≃ V2 a b := Equiv.ofBijective f hbij
  have hP0 : P ⟨0, hab_pos⟩ = q.iota := rfl
  have hP_step : ∀ i j : Fin (a * b), j.val = i.val + 1 → P j = q.stepPerm (P i) := by
    intro i j hij
    change (q.stepPerm^[j.val]) q.iota = q.stepPerm ((q.stepPerm^[i.val]) q.iota)
    rw [hij, Function.iterate_succ_apply']
  have hPlast : P ⟨a * b - 1, by omega⟩ = q.tau := by
    obtain ⟨k, hk⟩ := P.surjective (q.stepPerm (P ⟨a * b - 1, by omega⟩))
    have hk0 : k.val = 0 := by
      by_contra hne0
      have hk1 : 1 ≤ k.val := by omega
      have hstep := hP_step ⟨k.val - 1, by omega⟩ k (by dsimp; omega)
      rw [hstep] at hk
      have hfin := P.injective (q.stepPerm.injective hk)
      have hval : k.val - 1 = a * b - 1 := congrArg Fin.val hfin
      omega
    have hk_eq : k = ⟨0, hab_pos⟩ := Fin.ext hk0
    rw [hk_eq, hP0] at hk
    have htau : q.stepPerm q.tau = q.iota := by rw [q.step_eq, if_pos rfl]
    exact q.stepPerm.injective (hk.symm.trans htau.symm)
  refine ⟨P, hP0, hPlast, fun i j hij => ?_⟩
  have hi_ne : P i ≠ q.tau := by
    rw [← hPlast]
    intro h
    have hval : i.val = a * b - 1 := congrArg Fin.val (P.injective h)
    omega
  refine ⟨?_, hi_ne⟩
  rw [hP_step i j hij, q.step_eq, if_neg hi_ne]

lemma exists_2d_paths_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∃ P1 P2 : Fin (a * b) ≃ V2 a b,
      (∀ i j : Fin (a * b), j.val = i.val + 1 →
        P1 j - P1 i = (1, 0) ∨ P1 j - P1 i = (0, 1)) ∧
      (∀ i j : Fin (a * b), j.val = i.val + 1 →
        P2 j - P2 i = (1, 0) ∨ P2 j - P2 i = (0, 1)) ∧
      (∀ i j i' j' : Fin (a * b), j.val = i.val + 1 → j'.val = i'.val + 1 →
        ¬ (P1 i = P2 i' ∧ P1 j = P2 j')) ∧
      P1 ⟨0, Nat.mul_pos (by omega) (by omega)⟩ ≠ P2 ⟨0, Nat.mul_pos (by omega) (by omega)⟩ ∧
      P1 ⟨a * b - 1, by have : 0 < a * b := Nat.mul_pos (by omega) (by omega); omega⟩ ≠
        P2 ⟨a * b - 1, by have : 0 < a * b := Nat.mul_pos (by omega) (by omega); omega⟩ := by
  have hb : 2 ≤ b := by omega
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  set g := Nat.gcd a b
  set L := a * b / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have hgL : g * L = a * b := Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b)
  have hL_pos : 0 < L := by
    have : g ≤ a := Nat.gcd_le_left b (by omega)
    exact Nat.div_pos (by nlinarith) hg_pos
  have hpack : ∀ q1 q2 : QPath a b,
      IsSingleCycle q1.stepPerm → IsSingleCycle q2.stepPerm →
      q2.iota ≠ q1.iota → q2.tau ≠ q1.tau → q1.ArcDisjoint q2 →
      ∃ P1 P2 : Fin (a * b) ≃ V2 a b,
        (∀ i j : Fin (a * b), j.val = i.val + 1 → P1 j - P1 i = (1, 0) ∨ P1 j - P1 i = (0, 1)) ∧
        (∀ i j : Fin (a * b), j.val = i.val + 1 → P2 j - P2 i = (1, 0) ∨ P2 j - P2 i = (0, 1)) ∧
        (∀ i j i' j' : Fin (a * b), j.val = i.val + 1 → j'.val = i'.val + 1 →
          ¬ (P1 i = P2 i' ∧ P1 j = P2 j')) ∧
        P1 ⟨0, Nat.mul_pos (by omega) (by omega)⟩ ≠ P2 ⟨0, Nat.mul_pos (by omega) (by omega)⟩ ∧
        P1 ⟨a * b - 1, by have : 0 < a * b := Nat.mul_pos (by omega) (by omega); omega⟩ ≠
          P2 ⟨a * b - 1, by have : 0 < a * b := Nat.mul_pos (by omega) (by omega); omega⟩ := by
    intro q1 q2 hcyc1 hcyc2 hiota htau hdisj
    obtain ⟨P1, hP1_0, hP1_last, hP1_step⟩ := toHamPath2D ha hb q1 hcyc1
    obtain ⟨P2, hP2_0, hP2_last, hP2_step⟩ := toHamPath2D ha hb q2 hcyc2
    refine ⟨P1, P2, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have h1 := (hP1_step i j hij).1
      rw [h1, add_sub_cancel_left]
      cases q1.dir (P1 i) <;> simp [dirVec]
    · intro i j hij
      have h2 := (hP2_step i j hij).1
      rw [h2, add_sub_cancel_left]
      cases q2.dir (P2 i) <;> simp [dirVec]
    · intro i j i' j' hij hij' hpair
      have h1 := hP1_step i j hij
      have h2 := hP2_step i' j' hij'
      exact hdisj (P1 i) (P2 i') h1.2 h2.2 ⟨hpair.1, h1.1.symm.trans (hpair.2.trans h2.1)⟩
    · rw [hP1_0, hP2_0]; exact hiota.symm
    · rw [hP1_last, hP2_last]; exact htau.symm
  by_cases ha2 : a = 2
  · -- Case 1: a = 2
    have hb_le_L : b ≤ L := by
      have hg2 : g ≤ 2 := by rw [← ha2]; exact Nat.gcd_le_left b (by omega)
      nlinarith
    have hd_lt : b - 1 < L := by omega
    let q1 := buildH a b ha hb 0 (b - 1) hg_pos hd_lt
    have hq1_del : q1.delta2 = b - 1 := by
      simpa using buildH_delta2 a b ha hb 0 (b - 1) hg_pos hd_lt
    have hsum : (b - 1) + q1.delta2 = a * b - 2 := by rw [hq1_del, ha2]; omega
    have hcond : (b - 1) + q1.delta2 = a * b - 2 ∧ q1.delta2 + 2 ≤ a * b :=
      ⟨hsum, by rw [hq1_del, ha2]; omega⟩
    obtain ⟨q2, hq2_del, hiota, htau, hdisj⟩ :=
      exists_disjoint_qpath ha hb q1 (b - 1) (Or.inl hsum) (Or.inr hcond)
    by_cases h2div : 2 ∣ b
    · have hg_eq : g = 2 := by rw [show g = Nat.gcd a b from rfl, ha2]; exact Nat.gcd_eq_left h2div
      have hL_eq : L = b := by nlinarith
      have hα_lt : 0 < L := hL_pos
      have hα_a : ((0 : ℕ) : ZMod a) = (g : ZMod a) := by
        rw [hg_eq, ← ha2, Nat.cast_zero, ZMod.natCast_self]
      have hphi : IsSingleCycle (phiPerm L ((0 + (L - 0)) % L) (b - 1) hd_lt) := by
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := b) (r1 := (0 + (L - 0)) % L) (r2 := 0)
          (d1 := b - 1) (d2 := b - 1) hd_lt (by omega) hL_eq (by simp [hL_eq]) rfl
        rw [hcongr]
        exact phi_zero b (by omega)
      have hcyc1 : IsSingleCycle q1.stepPerm := by
        refine QPath.isSingleCycle_of_phi ha hb q1 0 hα_lt (dvd_zero b) hα_a ?_
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := L)
          (r1 := (q1.delta2 / L + (L - 0)) % L) (r2 := (0 + (L - 0)) % L)
          (d1 := q1.delta2 % L) (d2 := b - 1)
          (Nat.mod_lt _ hL_pos) hd_lt rfl
          (by rw [hq1_del, Nat.div_eq_of_lt hd_lt])
          (by rw [hq1_del, Nat.mod_eq_of_lt hd_lt])
        rw [hcongr]; exact hphi
      have hcyc2 : IsSingleCycle q2.stepPerm := by
        refine QPath.isSingleCycle_of_phi ha hb q2 0 hα_lt (dvd_zero b) hα_a ?_
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := L)
          (r1 := (q2.delta2 / L + (L - 0)) % L) (r2 := (0 + (L - 0)) % L)
          (d1 := q2.delta2 % L) (d2 := b - 1)
          (Nat.mod_lt _ hL_pos) hd_lt rfl
          (by rw [hq2_del, Nat.div_eq_of_lt hd_lt])
          (by rw [hq2_del, Nat.mod_eq_of_lt hd_lt])
        rw [hcongr]; exact hphi
      exact hpack q1 q2 hcyc1 hcyc2 hiota htau hdisj
    · have hg_eq : g = 1 := by
        have hle : g ≤ 2 := by rw [show g = Nat.gcd a b from rfl, ha2]; exact Nat.gcd_le_left b (by omega)
        have hne2 : g ≠ 2 := by
          intro h2
          exact h2div (h2 ▸ Nat.gcd_dvd_right a b)
        omega
      have hL_eq : L = 2 * b := by rw [ha2] at hgL; nlinarith
      have hα_lt : b < L := by omega
      have hα_a : ((b : ℕ) : ZMod a) = (g : ZMod a) := by
        have hmod : b % 2 = 1 := by omega
        rw [hg_eq]
        subst ha2
        have hdiv := Nat.div_add_mod b 2
        conv_lhs => rw [← hdiv, hmod]
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add]
      have hphi : IsSingleCycle (phiPerm L ((0 + (L - b)) % L) (b - 1) hd_lt) := by
        have hgcd_eq : Nat.gcd (2 * b) b = b := Nat.gcd_eq_right (dvd_mul_left b 2)
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := 2 * b) (r1 := (0 + (L - b)) % L) (r2 := b)
          (d1 := b - 1) (d2 := Nat.gcd (2 * b) b - 1)
          hd_lt (by rw [hgcd_eq]; omega) hL_eq
          (by rw [hL_eq, Nat.zero_add, show 2 * b - b = b by omega, Nat.mod_mod])
          (by rw [hgcd_eq])
        rw [hcongr]
        exact phi_gcd_min (2 * b) b (by omega)
      have hcyc1 : IsSingleCycle q1.stepPerm := by
        refine QPath.isSingleCycle_of_phi ha hb q1 b hα_lt (dvd_refl b) hα_a ?_
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := L)
          (r1 := (q1.delta2 / L + (L - b)) % L) (r2 := (0 + (L - b)) % L)
          (d1 := q1.delta2 % L) (d2 := b - 1)
          (Nat.mod_lt _ hL_pos) hd_lt rfl
          (by rw [hq1_del, Nat.div_eq_of_lt hd_lt])
          (by rw [hq1_del, Nat.mod_eq_of_lt hd_lt])
        rw [hcongr]; exact hphi
      have hcyc2 : IsSingleCycle q2.stepPerm := by
        refine QPath.isSingleCycle_of_phi ha hb q2 b hα_lt (dvd_refl b) hα_a ?_
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := L)
          (r1 := (q2.delta2 / L + (L - b)) % L) (r2 := (0 + (L - b)) % L)
          (d1 := q2.delta2 % L) (d2 := b - 1)
          (Nat.mod_lt _ hL_pos) hd_lt rfl
          (by rw [hq2_del, Nat.div_eq_of_lt hd_lt])
          (by rw [hq2_del, Nat.mod_eq_of_lt hd_lt])
        rw [hcongr]; exact hphi
      exact hpack q1 q2 hcyc1 hcyc2 hiota htau hdisj
  · have ha3 : 3 ≤ a := by omega
    by_cases hdiv : a ∣ b
    · -- Case 2: 3 ≤ a and a ∣ b
      have hg_eq : g = a := Nat.gcd_eq_left hdiv
      have hL_eq : L = b := by
        rw [hg_eq] at hgL
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) hgL
      have hα_lt : 0 < L := hL_pos
      have hα_a : ((0 : ℕ) : ZMod a) = (g : ZMod a) := by
        rw [hg_eq, Nat.cast_zero, ZMod.natCast_self]
      set t2 := a - 2
      set d2 := Nat.gcd b (a - 2) - 1
      have hd2_lt_b : d2 < b := by
        have h1 := Nat.gcd_le_left (a - 2) (by omega : 0 < b)
        have h2 := Nat.gcd_pos_of_pos_left (a - 2) (by omega : 0 < b)
        omega
      set j := (b - 1 - d2) / 2
      set t1 := 1
      set d1 := 2 * j
      have hd1_lt_L : d1 < L := by omega
      have ht1_lt_g : t1 < g := by omega
      let q1 := buildH a b ha hb t1 d1 ht1_lt_g hd1_lt_L
      have hq1_del : q1.delta2 = L + d1 := by
        have := buildH_delta2 a b ha hb t1 d1 ht1_lt_g hd1_lt_L
        simpa [t1] using this
      let k2 := t2 * L + d2
      have hsum : k2 + q1.delta2 = a * b - 2 ∨ k2 + q1.delta2 = a * b - 1 ∨ k2 + q1.delta2 = a * b := by
        have h2 : (a - 1) * b + b = a * b := by
          calc (a - 1) * b + b = (a - 1 + 1) * b := by rw [Nat.add_mul, one_mul]
            _ = a * b := by congr 1; omega
        have h1 : t2 * b + b = (a - 1) * b := by
          calc t2 * b + b = (t2 + 1) * b := by rw [Nat.add_mul, one_mul]
            _ = (a - 1) * b := by congr 1; omega
        have h3 : k2 + q1.delta2 = (a - 1) * b + d2 + 2 * j := by
          dsimp only [k2, d1]
          rw [hq1_del, hL_eq]
          omega
        omega
      have hcond1 : 2 ≤ q1.delta2 ∧ q1.delta2 + 3 ≤ a * b := by
        rw [hq1_del, hL_eq]
        have h3b : 3 * b ≤ a * b := Nat.mul_le_mul_right b ha3
        omega
      obtain ⟨q2, hq2_del, hiota, htau, hdisj⟩ :=
        exists_disjoint_qpath ha hb q1 k2 hsum (Or.inl hcond1)
      have hcyc1 : IsSingleCycle q1.stepPerm := by
        refine QPath.isSingleCycle_of_phi ha hb q1 0 hα_lt (dvd_zero b) hα_a ?_
        have hdiv1 : q1.delta2 / L = 1 := by
          rw [hq1_del, show L + d1 = L * 1 + d1 by ring, Nat.mul_add_div hL_pos,
              Nat.div_eq_of_lt hd1_lt_L, add_zero]
        have hmod1 : q1.delta2 % L = d1 := by
          rw [hq1_del, show L + d1 = L * 1 + d1 by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hd1_lt_L]
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := b)
          (r1 := (q1.delta2 / L + (L - 0)) % L) (r2 := 1)
          (d1 := q1.delta2 % L) (d2 := 2 * j)
          (Nat.mod_lt _ hL_pos) (by omega) hL_eq
          (by rw [hdiv1, hL_eq, Nat.sub_zero, Nat.mod_mod, Nat.add_mod_right])
          hmod1
        rw [hcongr]
        exact phi_one_even b j (by omega)
      have hcyc2 : IsSingleCycle q2.stepPerm := by
        refine QPath.isSingleCycle_of_phi ha hb q2 0 hα_lt (dvd_zero b) hα_a ?_
        have hd2_lt_L : d2 < L := by omega
        have hdiv2 : q2.delta2 / L = t2 := by
          rw [hq2_del]
          dsimp only [k2]
          rw [Nat.mul_comm t2 L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hd2_lt_L, add_zero]
        have hmod2 : q2.delta2 % L = d2 := by
          rw [hq2_del]
          dsimp only [k2]
          rw [Nat.mul_comm t2 L, Nat.mul_add_mod, Nat.mod_eq_of_lt hd2_lt_L]
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := b)
          (r1 := (q2.delta2 / L + (L - 0)) % L) (r2 := a - 2)
          (d1 := q2.delta2 % L) (d2 := Nat.gcd b (a - 2) - 1)
          (Nat.mod_lt _ hL_pos) hd2_lt_b hL_eq
          (by rw [hdiv2, hL_eq, Nat.sub_zero, Nat.mod_mod, Nat.add_mod_right])
          hmod2
        rw [hcongr]
        exact phi_gcd_min b (a - 2) (by omega)
      exact hpack q1 q2 hcyc1 hcyc2 hiota htau hdisj
    · -- Case 3: 3 ≤ a and ¬ a ∣ b
      set A := a / g
      have hAg : A * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
      have hL_eq : L = A * b := by
        have h1 : a * b = g * (A * b) := by rw [← hAg]; ring
        rw [show L = a * b / g from rfl, h1, Nat.mul_div_cancel_left _ hg_pos]
      obtain ⟨c, hc1, hcA, hcop_cA, har, hgcd_r, hcast_cb⟩ := exists_c_coprime a b ha hab hdiv
      have hcA' : c < A := hcA
      have hA2 : 2 ≤ A := by omega
      set α := c * b
      have hα_lt : α < L := by rw [hL_eq]; exact Nat.mul_lt_mul_of_pos_right hcA' (by omega)
      have hα_b : b ∣ α := dvd_mul_left b c
      have hα_a : (α : ZMod a) = (g : ZMod a) := by simpa [α] using hcast_cb
      obtain ⟨d2p, hd2p_lo, hd2p_hi, hd2p_lt, hphi_d2p⟩ :=
        exists_hi_good a b c ha3 hab hdiv hc1 hcA har hgcd_r
      have hd2p_lt_L : d2p < L := by rw [hL_eq]; exact hd2p_lt
      set t2 := g - 1
      set d2 := L - 1 - d2p
      have hd2_lt : d2 < L := by omega
      set j := if d2p = b - 2 then 0 else (d2p - (b - 1)) / 2
      have hj_le : j ≤ (b - 1) / 2 := by
        dsimp only [j]
        split_ifs <;> omega
      set d1 := b - 1 + 2 * j
      have hd1_lt_L : d1 < L := by
        rw [hL_eq]
        have : 2 * j ≤ b - 1 := by omega
        have : 2 * b ≤ A * b := Nat.mul_le_mul_right b hA2
        omega
      let q1 := buildH a b ha hb 0 d1 hg_pos hd1_lt_L
      have hq1_del : q1.delta2 = d1 := by
        simpa using buildH_delta2 a b ha hb 0 d1 hg_pos hd1_lt_L
      let k2 := t2 * L + d2
      have hL_le_ab : L ≤ a * b := by
        rw [← hgL]
        exact Nat.le_mul_of_pos_left L hg_pos
      have hk2_eq : k2 = a * b - 1 - d2p := by
        have h1 : t2 * L + L = g * L := by
          calc t2 * L + L = (t2 + 1) * L := by rw [Nat.add_mul, one_mul]
            _ = g * L := by congr 1; omega
        dsimp only [k2, d2]
        omega
      have hsum : k2 + q1.delta2 = a * b - 2 ∨ k2 + q1.delta2 = a * b - 1 ∨ k2 + q1.delta2 = a * b := by
        rw [hk2_eq, hq1_del]
        by_cases hcase : d2p = b - 2
        · right; right
          have hj0 : j = 0 := if_pos hcase
          omega
        · have hj_eq : j = (d2p - (b - 1)) / 2 := if_neg hcase
          omega
      have hcond1 : 2 ≤ q1.delta2 ∧ q1.delta2 + 3 ≤ a * b := by
        rw [hq1_del]
        have hab_lt : a < b := by
          by_contra h
          exact hdiv ((show a = b by omega) ▸ dvd_refl a)
        have h3b : 3 * b ≤ a * b := Nat.mul_le_mul_right b ha3
        omega
      obtain ⟨q2, hq2_del, hiota, htau, hdisj⟩ :=
        exists_disjoint_qpath ha hb q1 k2 hsum (Or.inl hcond1)
      have hcyc1 : IsSingleCycle q1.stepPerm := by
        refine QPath.isSingleCycle_of_phi ha hb q1 α hα_lt hα_b hα_a ?_
        have hdiv1 : q1.delta2 / L = 0 := by rw [hq1_del, Nat.div_eq_of_lt hd1_lt_L]
        have hmod1 : q1.delta2 % L = d1 := by rw [hq1_del, Nat.mod_eq_of_lt hd1_lt_L]
        have hLA : L - α = (A - c) * b := by rw [hL_eq, Nat.sub_mul]
        have hcop_sub : Nat.Coprime (A - c) A := by
          rw [Nat.Coprime, Nat.gcd_comm]
          have h1 := gcd_sub_left_of_le (le_of_lt hcA')
          have hcop_cA' : Nat.Coprime A c := hcop_cA.symm
          have h2 : Nat.gcd A (A - c) = Nat.gcd A c := by
            have h3 := gcd_sub_left_of_le (show A - c ≤ A by omega)
            have h4 : A - (A - c) = c := by omega
            rw [h4] at h3
            rw [← h3, Nat.gcd_comm, h1]
          rw [h2]
          exact hcop_cA'
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := A * b)
          (r1 := (q1.delta2 / L + (L - α)) % L) (r2 := (A - c) * b)
          (d1 := q1.delta2 % L) (d2 := b - 1 + 2 * j)
          (Nat.mod_lt _ hL_pos) (by rw [← hL_eq]; exact hd1_lt_L)
          hL_eq
          (by rw [hdiv1, Nat.zero_add, hLA, hL_eq, Nat.mod_mod])
          hmod1
        rw [hcongr]
        exact phi_string b A (A - c) j hb hA2 (by omega) (by omega) hcop_sub hj_le
      have hcyc2 : IsSingleCycle q2.stepPerm := by
        refine QPath.isSingleCycle_of_phi ha hb q2 α hα_lt hα_b hα_a ?_
        have hdiv2 : q2.delta2 / L = t2 := by
          rw [hq2_del]
          dsimp only [k2]
          rw [Nat.mul_comm t2 L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hd2_lt, add_zero]
        have hmod2 : q2.delta2 % L = d2 := by
          rw [hq2_del]
          dsimp only [k2]
          rw [Nat.mul_comm t2 L, Nat.mul_add_mod, Nat.mod_eq_of_lt hd2_lt]
        have hg_lt_cb : g < c * b := by
          have h1 : g ≤ a := Nat.gcd_le_left b (by omega)
          have h2 : a < b := by
            by_contra h; exact hdiv ((show a = b by omega) ▸ dvd_refl a)
          have h3 : b ≤ c * b := Nat.le_mul_of_pos_left b hc1
          omega
        have hr_lt : c * b - g < A * b := by
          have : c * b < A * b := Nat.mul_lt_mul_of_pos_right hcA' (by omega)
          omega
        have hsymm := (phi_symm (A * b) (c * b - g) d2p hd2p_lt hr_lt).mp hphi_d2p
        have hr_eq : A * b - 1 - (c * b - g) = t2 + (L - α) := by
          rw [hL_eq]; omega
        have hd_eq : A * b - 1 - d2p = d2 := by rw [← hL_eq]
        have hcongr := isSingleCycle_phi_congr
          (L1 := L) (L2 := A * b)
          (r1 := (q2.delta2 / L + (L - α)) % L) (r2 := A * b - 1 - (c * b - g))
          (d1 := q2.delta2 % L) (d2 := A * b - 1 - d2p)
          (Nat.mod_lt _ hL_pos) (by omega) hL_eq
          (by rw [hdiv2, hr_eq, hL_eq, Nat.mod_mod])
          (by rw [hmod2, hd_eq])
        rw [hcongr]
        exact hsymm
      exact hpack q1 q2 hcyc1 hcyc2 hiota htau hdisj

lemma laminate_3d (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hc : 2 ≤ c) :
    ∃ f g : Fin (a * b * c) ≃ OMA.S_arxiv_2203_11017.V a b c,
      OMA.S_arxiv_2203_11017.IsHamPath f ∧ OMA.S_arxiv_2203_11017.IsHamPath g ∧
      ∀ i j i' j' : Fin (a * b * c), j.val = i.val + 1 → j'.val = i'.val + 1 →
        ¬ (f i = g i' ∧ f j = g j') := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero c := ⟨by omega⟩
  obtain ⟨P1, P2, hP1, hP2, hdisj, hiota, htau⟩ := exists_2d_paths_le a b ha hab
  let N := a * b
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  let ι1 := P1 ⟨0, hN_pos⟩
  let ι2 := P2 ⟨0, hN_pos⟩
  let τ1 := P1 ⟨N - 1, by omega⟩
  let τ2 := P2 ⟨N - 1, by omega⟩
  let σ : ℕ → V2 a b := Nat.rec (0, 0) fun z sz =>
    if z % 2 = 0 then sz + τ1 + τ2 else sz - ι1 - ι2
  have hσ_succ : ∀ z : ℕ, σ (z + 1) = if z % 2 = 0 then σ z + τ1 + τ2 else σ z - ι1 - ι2 :=
    fun _ => rfl
  let mkV : V2 a b → ℕ → OMA.S_arxiv_2203_11017.V a b c :=
    fun p z => (p.1, p.2, (z : ZMod c))
  let f2d : Fin (a * b * c) → V2 a b := fun k =>
    let z := k.val / N
    let t := k.val % N
    if z % 2 = 0 then σ z + P1 ⟨t, Nat.mod_lt _ hN_pos⟩
    else σ z - P2 ⟨N - 1 - t, by have := Nat.mod_lt k.val hN_pos; omega⟩
  let g2d : Fin (a * b * c) → V2 a b := fun k =>
    let z := k.val / N
    let t := k.val % N
    if z % 2 = 0 then σ z + P2 ⟨t, Nat.mod_lt _ hN_pos⟩
    else σ z - P1 ⟨N - 1 - t, by have := Nat.mod_lt k.val hN_pos; omega⟩
  let fFun : Fin (a * b * c) → OMA.S_arxiv_2203_11017.V a b c := fun k => mkV (f2d k) (k.val / N)
  let gFun : Fin (a * b * c) → OMA.S_arxiv_2203_11017.V a b c := fun k => mkV (g2d k) (k.val / N)
  have hdiv_lt : ∀ k : Fin (a * b * c), k.val / N < c := fun k =>
    Nat.div_lt_of_lt_mul k.isLt
  have hz_inj : ∀ k1 k2 : Fin (a * b * c),
      ((k1.val / N : ℕ) : ZMod c) = ((k2.val / N : ℕ) : ZMod c) → k1.val / N = k2.val / N := by
    intro k1 k2 hEq
    have h1 := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (hdiv_lt k1), Nat.mod_eq_of_lt (hdiv_lt k2)] at h1
    exact h1
  have hf_inj : Function.Injective fFun := by
    intro k1 k2 hEq
    have hz : k1.val / N = k2.val / N := hz_inj k1 k2 (congrArg (fun v => v.2.2) hEq)
    have h2d : f2d k1 = f2d k2 :=
      Prod.ext (congrArg (fun v => v.1) hEq) (congrArg (fun v => v.2.1) hEq)
    have ht : k1.val % N = k2.val % N := by
      dsimp only [f2d] at h2d
      rw [hz] at h2d
      by_cases heven : k2.val / N % 2 = 0
      · rw [if_pos heven, if_pos heven] at h2d
        exact congrArg Fin.val (P1.injective (add_left_cancel h2d))
      · rw [if_neg heven, if_neg heven] at h2d
        have hP : N - 1 - k1.val % N = N - 1 - k2.val % N :=
          congrArg Fin.val (P2.injective (sub_right_inj.mp h2d))
        have hlt1 := Nat.mod_lt k1.val hN_pos
        have hlt2 := Nat.mod_lt k2.val hN_pos
        omega
    apply Fin.ext
    have h1 := Nat.div_add_mod k1.val N
    have h2 := Nat.div_add_mod k2.val N
    rw [hz, ht] at h1
    omega
  have hg_inj : Function.Injective gFun := by
    intro k1 k2 hEq
    have hz : k1.val / N = k2.val / N := hz_inj k1 k2 (congrArg (fun v => v.2.2) hEq)
    have h2d : g2d k1 = g2d k2 :=
      Prod.ext (congrArg (fun v => v.1) hEq) (congrArg (fun v => v.2.1) hEq)
    have ht : k1.val % N = k2.val % N := by
      dsimp only [g2d] at h2d
      rw [hz] at h2d
      by_cases heven : k2.val / N % 2 = 0
      · rw [if_pos heven, if_pos heven] at h2d
        exact congrArg Fin.val (P2.injective (add_left_cancel h2d))
      · rw [if_neg heven, if_neg heven] at h2d
        have hP : N - 1 - k1.val % N = N - 1 - k2.val % N :=
          congrArg Fin.val (P1.injective (sub_right_inj.mp h2d))
        have hlt1 := Nat.mod_lt k1.val hN_pos
        have hlt2 := Nat.mod_lt k2.val hN_pos
        omega
    apply Fin.ext
    have h1 := Nat.div_add_mod k1.val N
    have h2 := Nat.div_add_mod k2.val N
    rw [hz, ht] at h1
    omega
  have hcard : Fintype.card (Fin (a * b * c)) = Fintype.card (OMA.S_arxiv_2203_11017.V a b c) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
        Nat.mul_assoc]
  let f : Fin (a * b * c) ≃ OMA.S_arxiv_2203_11017.V a b c :=
    Equiv.ofBijective fFun ((Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hf_inj, hcard⟩)
  let g : Fin (a * b * c) ≃ OMA.S_arxiv_2203_11017.V a b c :=
    Equiv.ofBijective gFun ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hg_inj, hcard⟩)
  have hdiv_mod_succ : ∀ i j : Fin (a * b * c), j.val = i.val + 1 →
      (i.val % N + 1 < N → j.val / N = i.val / N ∧ j.val % N = i.val % N + 1) ∧
      (i.val % N + 1 = N → j.val / N = i.val / N + 1 ∧ j.val % N = 0) := by
    intro i j hij
    have hdiv_i := Nat.div_add_mod i.val N
    constructor
    · intro hlt
      have h1 : j.val = N * (i.val / N) + (i.val % N + 1) := by omega
      constructor
      · rw [h1, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hlt, add_zero]
      · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    · intro heq
      have h1 : j.val = N * (i.val / N + 1) + 0 := by rw [Nat.mul_add, mul_one]; omega
      constructor
      · rw [h1, Nat.mul_add_div hN_pos]; simp
      · rw [h1, Nat.mul_add_mod]; simp
  have hf_arc : OMA.S_arxiv_2203_11017.IsHamPath f := by
    intro i j hij
    have hltN := Nat.mod_lt i.val hN_pos
    by_cases hstep : i.val % N + 1 < N
    · obtain ⟨hzj, htj⟩ := (hdiv_mod_succ i j hij).1 hstep
      have hdiff3 : (f j).2.2 - (f i).2.2 = 0 := by
        change ((j.val / N : ℕ) : ZMod c) - ((i.val / N : ℕ) : ZMod c) = 0
        rw [hzj, sub_self]
      have hdiff2d : f2d j - f2d i = (1, 0) ∨ f2d j - f2d i = (0, 1) := by
        dsimp only [f2d]
        rw [hzj]
        by_cases heven : i.val / N % 2 = 0
        · rw [if_pos heven, if_pos heven, add_sub_add_left_eq_sub]
          exact hP1 ⟨i.val % N, hltN⟩ ⟨j.val % N, Nat.mod_lt _ hN_pos⟩ htj
        · rw [if_neg heven, if_neg heven]
          have hsub : (σ (i.val / N) - P2 ⟨N - 1 - j.val % N, by omega⟩) -
              (σ (i.val / N) - P2 ⟨N - 1 - i.val % N, by omega⟩) =
              P2 ⟨N - 1 - i.val % N, by omega⟩ - P2 ⟨N - 1 - j.val % N, by omega⟩ := by
            ext <;> dsimp <;> ring
          rw [hsub]
          exact hP2 ⟨N - 1 - j.val % N, by omega⟩ ⟨N - 1 - i.val % N, by omega⟩ (by dsimp; omega)
      rcases hdiff2d with h1 | h2
      · left
        exact Prod.ext (congrArg (fun p : V2 a b => p.1) h1)
          (Prod.ext (congrArg (fun p : V2 a b => p.2) h1) hdiff3)
      · right; left
        exact Prod.ext (congrArg (fun p : V2 a b => p.1) h2)
          (Prod.ext (congrArg (fun p : V2 a b => p.2) h2) hdiff3)
    · have heq : i.val % N + 1 = N := by omega
      obtain ⟨hzj, htj⟩ := (hdiv_mod_succ i j hij).2 heq
      right; right
      have hdiff3 : (f j).2.2 - (f i).2.2 = 1 := by
        change ((j.val / N : ℕ) : ZMod c) - ((i.val / N : ℕ) : ZMod c) = 1
        rw [hzj]; push_cast; ring
      have hdiff2d : f2d j - f2d i = (0, 0) := by
        dsimp only [f2d]
        rw [hzj, hσ_succ]
        by_cases heven : i.val / N % 2 = 0
        · have hodd : ¬ (i.val / N + 1) % 2 = 0 := by omega
          rw [if_neg hodd, if_pos heven, if_pos heven]
          have hidx1 : (⟨i.val % N, hltN⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨N - 1 - j.val % N, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2]
          change (σ (i.val / N) + τ1 + τ2 - τ2) - (σ (i.val / N) + τ1) = (0, 0)
          ext <;> dsimp <;> ring
        · have heven2 : (i.val / N + 1) % 2 = 0 := by omega
          rw [if_pos heven2, if_neg heven, if_neg heven]
          have hidx1 : (⟨N - 1 - i.val % N, by omega⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨j.val % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2]
          change (σ (i.val / N) - ι1 - ι2 + ι1) - (σ (i.val / N) - ι2) = (0, 0)
          ext <;> dsimp <;> ring
      exact Prod.ext (congrArg (fun p : V2 a b => p.1) hdiff2d)
        (Prod.ext (congrArg (fun p : V2 a b => p.2) hdiff2d) hdiff3)
  have hg_arc : OMA.S_arxiv_2203_11017.IsHamPath g := by
    intro i j hij
    have hltN := Nat.mod_lt i.val hN_pos
    by_cases hstep : i.val % N + 1 < N
    · obtain ⟨hzj, htj⟩ := (hdiv_mod_succ i j hij).1 hstep
      have hdiff3 : (g j).2.2 - (g i).2.2 = 0 := by
        change ((j.val / N : ℕ) : ZMod c) - ((i.val / N : ℕ) : ZMod c) = 0
        rw [hzj, sub_self]
      have hdiff2d : g2d j - g2d i = (1, 0) ∨ g2d j - g2d i = (0, 1) := by
        dsimp only [g2d]
        rw [hzj]
        by_cases heven : i.val / N % 2 = 0
        · rw [if_pos heven, if_pos heven, add_sub_add_left_eq_sub]
          exact hP2 ⟨i.val % N, hltN⟩ ⟨j.val % N, Nat.mod_lt _ hN_pos⟩ htj
        · rw [if_neg heven, if_neg heven]
          have hsub : (σ (i.val / N) - P1 ⟨N - 1 - j.val % N, by omega⟩) -
              (σ (i.val / N) - P1 ⟨N - 1 - i.val % N, by omega⟩) =
              P1 ⟨N - 1 - i.val % N, by omega⟩ - P1 ⟨N - 1 - j.val % N, by omega⟩ := by
            ext <;> dsimp <;> ring
          rw [hsub]
          exact hP1 ⟨N - 1 - j.val % N, by omega⟩ ⟨N - 1 - i.val % N, by omega⟩ (by dsimp; omega)
      rcases hdiff2d with h1 | h2
      · left
        exact Prod.ext (congrArg (fun p : V2 a b => p.1) h1)
          (Prod.ext (congrArg (fun p : V2 a b => p.2) h1) hdiff3)
      · right; left
        exact Prod.ext (congrArg (fun p : V2 a b => p.1) h2)
          (Prod.ext (congrArg (fun p : V2 a b => p.2) h2) hdiff3)
    · have heq : i.val % N + 1 = N := by omega
      obtain ⟨hzj, htj⟩ := (hdiv_mod_succ i j hij).2 heq
      right; right
      have hdiff3 : (g j).2.2 - (g i).2.2 = 1 := by
        change ((j.val / N : ℕ) : ZMod c) - ((i.val / N : ℕ) : ZMod c) = 1
        rw [hzj]; push_cast; ring
      have hdiff2d : g2d j - g2d i = (0, 0) := by
        dsimp only [g2d]
        rw [hzj, hσ_succ]
        by_cases heven : i.val / N % 2 = 0
        · have hodd : ¬ (i.val / N + 1) % 2 = 0 := by omega
          rw [if_neg hodd, if_pos heven, if_pos heven]
          have hidx1 : (⟨i.val % N, hltN⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨N - 1 - j.val % N, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2]
          change (σ (i.val / N) + τ1 + τ2 - τ1) - (σ (i.val / N) + τ2) = (0, 0)
          ext <;> dsimp <;> ring
        · have heven2 : (i.val / N + 1) % 2 = 0 := by omega
          rw [if_pos heven2, if_neg heven, if_neg heven]
          have hidx1 : (⟨N - 1 - i.val % N, by omega⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨j.val % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2]
          change (σ (i.val / N) - ι1 - ι2 + ι2) - (σ (i.val / N) - ι1) = (0, 0)
          ext <;> dsimp <;> ring
      exact Prod.ext (congrArg (fun p : V2 a b => p.1) hdiff2d)
        (Prod.ext (congrArg (fun p : V2 a b => p.2) hdiff2d) hdiff3)
  refine ⟨f, g, hf_arc, hg_arc, ?_⟩
  intro i j i' j' hij hij' hpair
  obtain ⟨hEq1, hEq2⟩ := hpair
  have hzi : i.val / N = i'.val / N := hz_inj i i' (congrArg (fun v => v.2.2) hEq1)
  have hzj : j.val / N = j'.val / N := hz_inj j j' (congrArg (fun v => v.2.2) hEq2)
  have h2di : f2d i = g2d i' :=
    Prod.ext (congrArg (fun v => v.1) hEq1) (congrArg (fun v => v.2.1) hEq1)
  have h2dj : f2d j = g2d j' :=
    Prod.ext (congrArg (fun v => v.1) hEq2) (congrArg (fun v => v.2.1) hEq2)
  have hlti := Nat.mod_lt i.val hN_pos
  have hlti' := Nat.mod_lt i'.val hN_pos
  by_cases hstep : i.val % N + 1 < N
  · obtain ⟨hzji, htji⟩ := (hdiv_mod_succ i j hij).1 hstep
    have hstep' : i'.val % N + 1 < N := by
      by_contra hge
      have heq' : i'.val % N + 1 = N := by omega
      have h1 := ((hdiv_mod_succ i' j' hij').2 heq').1
      omega
    obtain ⟨hzji', htji'⟩ := (hdiv_mod_succ i' j' hij').1 hstep'
    dsimp only [f2d, g2d] at h2di h2dj
    rw [hzji, hzji', hzi] at h2dj
    rw [hzi] at h2di
    by_cases heven : i'.val / N % 2 = 0
    · rw [if_pos heven, if_pos heven] at h2di h2dj
      exact hdisj ⟨i.val % N, hlti⟩ ⟨j.val % N, Nat.mod_lt _ hN_pos⟩
        ⟨i'.val % N, hlti'⟩ ⟨j'.val % N, Nat.mod_lt _ hN_pos⟩
        htji htji' ⟨add_left_cancel h2di, add_left_cancel h2dj⟩
    · rw [if_neg heven, if_neg heven] at h2di h2dj
      exact hdisj ⟨N - 1 - j'.val % N, by omega⟩ ⟨N - 1 - i'.val % N, by omega⟩
        ⟨N - 1 - j.val % N, by omega⟩ ⟨N - 1 - i.val % N, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
        ⟨(sub_right_inj.mp h2dj).symm, (sub_right_inj.mp h2di).symm⟩
  · have heq : i.val % N + 1 = N := by omega
    obtain ⟨hzji, _⟩ := (hdiv_mod_succ i j hij).2 heq
    have heq' : i'.val % N + 1 = N := by
      by_contra hne
      have h1 := ((hdiv_mod_succ i' j' hij').1 (by omega)).1
      omega
    dsimp only [f2d, g2d] at h2di
    rw [hzi] at h2di
    by_cases heven : i'.val / N % 2 = 0
    · rw [if_pos heven, if_pos heven] at h2di
      have h1 : (⟨i.val % N, hlti⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨i'.val % N, hlti'⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2] at h2di
      exact htau (add_left_cancel h2di)
    · rw [if_neg heven, if_neg heven] at h2di
      have h1 : (⟨N - 1 - i.val % N, by omega⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨N - 1 - i'.val % N, by omega⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2] at h2di
      exact hiota (sub_right_inj.mp h2di).symm

lemma swap_ab_3d (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∃ f g : Fin (a * b * c) ≃ OMA.S_arxiv_2203_11017.V a b c,
      OMA.S_arxiv_2203_11017.IsHamPath f ∧ OMA.S_arxiv_2203_11017.IsHamPath g ∧
      ∀ i j i' j' : Fin (a * b * c), j.val = i.val + 1 → j'.val = i'.val + 1 →
        ¬ (f i = g i' ∧ f j = g j') := by
  by_cases hab : a ≤ b
  · exact laminate_3d a b c ha hab hc
  · obtain ⟨f0, g0, hf0, hg0, hdisj0⟩ := laminate_3d b a c hb (by omega) hc
    let eFin : Fin (a * b * c) ≃ Fin (b * a * c) := finCongr (by ring)
    let eV : OMA.S_arxiv_2203_11017.V b a c ≃ OMA.S_arxiv_2203_11017.V a b c := {
      toFun v := (v.2.1, v.1, v.2.2)
      invFun v := (v.2.1, v.1, v.2.2)
      left_inv _ := rfl
      right_inv _ := rfl
    }
    let f := eFin.trans (f0.trans eV)
    let g := eFin.trans (g0.trans eV)
    have harc : ∀ u v : OMA.S_arxiv_2203_11017.V b a c,
        OMA.S_arxiv_2203_11017.Arc u v → OMA.S_arxiv_2203_11017.Arc (eV u) (eV v) := by
      intro u v h
      rcases h with h1 | h2 | h3
      · right; left
        exact Prod.ext (congrArg (fun x => x.2.1) h1)
          (Prod.ext (congrArg (fun x => x.1) h1) (congrArg (fun x => x.2.2) h1))
      · left
        exact Prod.ext (congrArg (fun x => x.2.1) h2)
          (Prod.ext (congrArg (fun x => x.1) h2) (congrArg (fun x => x.2.2) h2))
      · right; right
        exact Prod.ext (congrArg (fun x => x.2.1) h3)
          (Prod.ext (congrArg (fun x => x.1) h3) (congrArg (fun x => x.2.2) h3))
    refine ⟨f, g, ?_, ?_, ?_⟩
    · intro i j hij
      exact harc _ _ (hf0 (eFin i) (eFin j) (by simpa [eFin] using hij))
    · intro i j hij
      exact harc _ _ (hg0 (eFin i) (eFin j) (by simpa [eFin] using hij))
    · intro i j i' j' hij hij' hpair
      exact hdisj0 (eFin i) (eFin j) (eFin i') (eFin j')
        (by simpa [eFin] using hij) (by simpa [eFin] using hij')
        ⟨eV.injective hpair.1, eV.injective hpair.2⟩

end OMA.Arxiv220311017

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11017.main :=
  fun a b c ha hb hc => OMA.Arxiv220311017.swap_ab_3d a b c ha hb hc
