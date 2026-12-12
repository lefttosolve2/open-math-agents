import OMAStatements.S_oeis_a369272

/- A369272. The computation records five frontiers of used multiples. After
   the transient, two different translations preserve every transition.
   The sieve below bounds all other choices, so these never disturb a
   frontier. At the end we use CRT at period boundaries to force every
   remaining prime infinitely often. -/

/- Basic facts about the greedy sequence. -/
section

open Finset OMA.S_oeis_a369272

namespace Original369

noncomputable section

def pr (n : ℕ) := lpnd (n * a (n - 1))
def past (n : ℕ) := (terms (n - 2)).toFinset

theorem len (n : ℕ) : (terms n).length = n + 1 := by
  induction n <;> simp [terms, *]

theorem at_prev (k : ℕ) : a (k + 1) = (terms k).getLastD 0 := by
  unfold a
  rw [terms, List.getD_append _ _ _ _ (by rw [len]; omega)]
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms, List.getD_append_right _ _ _ _ (by rw [len]; omega), len]
    simp

theorem at_step (k : ℕ) :
    a (k + 2) = OMA.S_oeis_a369272.next (k + 2) (terms k) := by
  rw [at_prev, terms]
  simp

theorem gate_mem {v : ℕ} (hv : 0 < v) :
    (lpnd v).Prime ∧ ¬lpnd v ∣ v := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (v + 1)
  exact Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬q ∣ v}) ⟨p, hp',
    fun h ↦ by have := Nat.le_of_dvd hv h; omega⟩

theorem gate_le {p v : ℕ} (hp : Nat.Prime p) (h : ¬p ∣ v) : lpnd v ≤ p :=
  Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬q ∣ v}) ⟨hp, h⟩

theorem positive (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      rw [at_step]
      let p := lpnd ((k+2) * (terms k).getLastD 0)
      have hp : 0 < p := (gate_mem (by
        rw [← at_prev]
        exact Nat.mul_pos (by omega) (ih (by omega)))).1.pos
      let y := (terms k).sum + 1
      have hu : p*y ∉ terms k := by
        intro h
        have := List.le_sum_of_mem h
        exact (Nat.not_succ_le_self _)
          (le_trans (Nat.le_mul_of_pos_left y hp) this)
      exact (Nat.sInf_mem
        (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ p ∣ m})
        ⟨p*y, by positivity, hu, dvd_mul_right _ _⟩).1

theorem prime_info {n : ℕ} (hn : 2 ≤ n) :
    (pr n).Prime ∧ ¬pr n ∣ n * a (n - 1) :=
  gate_mem (Nat.mul_pos (by omega) (positive _ (by omega)))

theorem pr_le {n q : ℕ} (h : q.Prime) (hd : ¬q ∣ n * a (n - 1)) : pr n ≤ q :=
  gate_le h hd

theorem smaller {n q : ℕ} (hq : q.Prime) (h : q < pr n) : q ∣ n * a (n - 1) := by
  by_contra hn
  exact h.not_ge (pr_le hq hn)

theorem next_spec {n : ℕ} (h : 2 ≤ n) :
    a n ∉ past n ∧ pr n ∣ a n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  have hq := (prime_info (show 2 ≤ k+2 by omega)).1.pos
  let p := pr (k+2)
  let y := (terms k).sum + 1
  have hu : p*y ∉ terms k := by
    intro h
    exact Nat.not_succ_le_self _ ((Nat.le_mul_of_pos_left y hq).trans
      (List.le_sum_of_mem h))
  have ht := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ p ∣ m})
    ⟨p*y, Nat.mul_pos hq (by simp [y]), hu, dvd_mul_right _ _⟩
  simp only [at_step, past, Nat.add_sub_cancel, List.mem_toFinset]
  have e : p = lpnd ((k+2) * (terms k).getLastD 0) := by
    simp [p, pr, at_prev]
  rw [show pr (k+2) = p by rfl]
  rw [e] at ht ⊢
  exact ht.2

theorem least {n m : ℕ} (h : 2 ≤ n) (hm : 0 < m) (hu : m ∉ past n)
    (hd : pr n ∣ m) : a n ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [at_step]
  simp only [past, Nat.add_sub_cancel, List.mem_toFinset] at hu
  rw [pr, show k + 2 - 1 = k + 1 by omega, at_prev] at hd
  exact Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧
    lpnd ((k+2)*(terms k).getLastD 0) ∣ x}) ⟨hm,hu,hd⟩

theorem past_step {n : ℕ} (hn : 2 ≤ n) :
    past (n+1) = insert (a n) (past n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [past, show k+2+1-2 = k+1 by omega, Nat.add_sub_cancel, terms, at_step]
  ext x
  simp [or_comm]

theorem past_mem {n m : ℕ} (hn : 2 ≤ n) :
    m ∈ past n ↔ ∃ i, 1 ≤ i ∧ i < n ∧ a i = m := by
  induction n,hn using Nat.le_induction with
  | base =>
    change m ∈ ({1} : Finset ℕ) ↔ _
    rw [mem_singleton]
    exact ⟨fun h ↦ ⟨1,by omega,by omega,by rw [h];rfl⟩,fun ⟨i,h1,h2,he⟩ ↦
      by rw [← he, show i = 1 by omega];rfl⟩
  | succ n hn ih =>
    rw [past_step hn, mem_insert, ih]
    exact ⟨fun h ↦ by
      rcases h with h | ⟨i,hi,hi',rfl⟩
      · exact ⟨n,by omega,by omega,h.symm⟩
      · exact ⟨i,hi,by omega,rfl⟩,
      fun ⟨i,hi,hi',he⟩ ↦ by
        rcases eq_or_lt_of_le (show i ≤ n by omega) with h|h
        · left; rw [← he,h]
        · exact .inr ⟨i,hi,h,he⟩⟩

theorem injective {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i = a j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((next_spec (n:=j) (by omega)).1
      ((past_mem (by omega)).2 ⟨i,hi,h,he⟩))
  · exact h
  · exact False.elim ((next_spec (n:=i) (by omega)).1
      ((past_mem (by omega)).2 ⟨j,hj,h,he.symm⟩))

end
end Original369

end

/- Two-sided elementary sieve with explicit error. -/
section

open Finset OMA.S_oeis_a369272

namespace Original369

def smalls (p : ℕ) := (range p).filter Nat.Prime
def piP (s : Finset ℕ) := ∏ r ∈ s, r
def phiP (s : Finset ℕ) := ∏ r ∈ s, (r - 1)
def errP (s : Finset ℕ) := 2 ^ #s

theorem mem_smalls {p r : ℕ} : r ∈ smalls p ↔ r < p ∧ r.Prime := by
  simp [smalls]

theorem piP_pos {s : Finset ℕ} (hs : ∀ r ∈ s, Nat.Prime r) : 0 < piP s :=
  prod_pos fun r hr ↦ (hs r hr).pos

theorem piP_dvd {s : Finset ℕ} {n : ℕ} (hs : ∀ r ∈ s, Nat.Prime r)
    (hd : ∀ r ∈ s, r ∣ n) : piP s ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp [piP]
  | @insert r s hr ih =>
    rw [forall_mem_insert] at hs hd
    have cop : r.Coprime (piP s) := by
      refine Nat.Coprime.prod_right ?_
      exact fun t ht ↦ (Nat.coprime_primes hs.1 (hs.2 t ht)).2
        (fun he ↦ hr (he ▸ ht))
    rw [piP, prod_insert hr]
    exact cop.mul_dvd_of_dvd_of_dvd hd.1 (ih hs.2 hd.2)

def bag (s : Finset ℕ) (m n : ℕ) :=
  (Icc 1 n).filter fun x ↦ m*x ≤ n ∧ ∀ r ∈ s, ¬r ∣ x

theorem mem_bag {s : Finset ℕ} {m n x : ℕ} (hm : 0 < m) :
    x ∈ bag s m n ↔ 0 < x ∧ m*x ≤ n ∧ ∀ r ∈ s, ¬r ∣ x := by
  simp only [bag, mem_filter, mem_Icc]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦
    ⟨⟨h.1, (Nat.le_mul_of_pos_left x hm).trans h.2.1⟩, h.2⟩⟩

theorem split_bag {s : Finset ℕ} {r m n : ℕ} (hr : r.Prime) (hs : ∀ t ∈ s, Nat.Prime t)
    (h : r ∉ s) (hm : 0 < m) :
    #(bag (insert r s) m n) + #(bag s (m*r) n) = #(bag s m n) := by
  have left : bag (insert r s) m n = (bag s m n).filter (fun x ↦ ¬r ∣ x) := by
    ext x
    simp only [mem_filter, mem_bag hm, forall_mem_insert]
    tauto
  have right : #(bag s (m*r) n) = #((bag s m n).filter (fun x ↦ r ∣ x)) := by
    refine card_bij (fun x _ ↦ r*x) ?_ ?_ ?_
    · intro x hx
      rw [mem_bag (by exact Nat.mul_pos hm hr.pos)] at hx
      rw [mem_filter, mem_bag hm]
      refine ⟨⟨Nat.mul_pos hr.pos hx.1, by rw [← mul_assoc]; exact hx.2.1, ?_⟩,
        dvd_mul_right _ _⟩
      intro t ht hd
      rcases (hs t ht).dvd_mul.mp hd with hd | hd
      · exact h (((Nat.prime_dvd_prime_iff_eq (hs t ht) hr).mp hd) ▸ ht)
      · exact hx.2.2 t ht hd
    · exact fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hr.pos he
    · intro y hy
      rw [mem_filter, mem_bag hm] at hy
      obtain ⟨⟨hy,hmy,hcop⟩,z,rfl⟩ := hy
      refine ⟨z, (mem_bag (Nat.mul_pos hm hr.pos)).2 ⟨Nat.pos_of_mul_pos_left hy,
        by rw [mul_assoc]; exact hmy, ?_⟩,rfl⟩
      exact fun t ht hd ↦ hcop t ht (dvd_mul_of_dvd_right hd r)
  rw [left, right, add_comm, card_filter_add_card_filter_not]

theorem sieve (s : Finset ℕ) (m n : ℕ) (hm : 0 < m) (hs : ∀ r ∈ s, Nat.Prime r) :
    n * phiP s ≤ (#(bag s m n) + errP s) * m * piP s ∧
    #(bag s m n) * m * piP s ≤ n * phiP s + errP s * m * piP s := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have hb : bag ∅ m n = Icc 1 (n / m) := by
      ext x
      simp only [mem_bag hm, mem_Icc, Nat.le_div_iff_mul_le hm, mul_comm x m]
      simp; omega
    simp only [hb, Nat.card_Icc, Nat.add_sub_cancel, phiP, piP, errP, prod_empty,
      card_empty, pow_zero, mul_one]
    have h1 := Nat.div_mul_le_self n m
    have h2 := Nat.mod_lt n hm
    have h3 := Nat.mod_add_div n m
    rw [mul_comm m] at h3
    rw [add_mul, one_mul]
    omega
  | @insert r s hr ih =>
    rw [forall_mem_insert] at hs
    have h1 := ih m hm hs.2
    have h2 := ih (m*r) (Nat.mul_pos hm hs.1.pos) hs.2
    have he := split_bag (n:=n) hs.1 hs.2 hr hm
    have hphi : phiP (insert r s) = (r-1)*phiP s := prod_insert hr
    have hp : piP (insert r s) = r*piP s := prod_insert hr
    have hd : errP (insert r s) = 2 * errP s := by
      rw [errP, card_insert_of_notMem hr, pow_succ', errP]
    rw [hphi, hp, hd, Nat.mul_sub_right_distrib, one_mul, Nat.mul_sub_left_distrib]
    have hv : phiP s ≤ r * phiP s := Nat.le_mul_of_pos_left _ hs.1.pos
    have hv' := Nat.mul_le_mul_left n hv
    rw [← he] at h1
    constructor
    · rw [Nat.sub_le_iff_le_add]
      nlinarith only [Nat.mul_le_mul_left r h1.1, h2.2]
    · rw [← Nat.sub_add_comm (Nat.mul_le_mul_left n hv)]
      rw [Nat.le_sub_iff_add_le (le_trans hv' (Nat.le_add_right _ _))]
      nlinarith only [Nat.mul_le_mul_left r h1.2, h2.1]

end Original369

end

/- Counting large gates by splitting small prime factors. -/
section

open Finset OMA.S_oeis_a369272

namespace Original369

noncomputable section

def fires (p n : ℕ) := (Ico 2 n).filter fun i ↦ p ≤ pr i

theorem fires_mem {p n i : ℕ} :
    i ∈ fires p n ↔ 2 ≤ i ∧ i < n ∧ p ≤ pr i := by
  simp only [fires, mem_filter, mem_Ico, and_assoc]

theorem fire_step {n : ℕ} (p : ℕ) (hn : 2 ≤ n) :
    #(fires p (n + 1)) = #(fires p n) + if p ≤ pr n then 1 else 0 := by
  by_cases h : p ≤ pr n
  · have he : fires p (n+1) = insert n (fires p n) := by
      ext x
      rw [fires_mem, mem_insert, fires_mem]
      constructor
      · rintro ⟨h1,h2,h3⟩
        exact (eq_or_lt_of_le (Nat.le_of_lt_succ h2)).imp id fun e ↦ ⟨h1,e,h3⟩
      · rintro (rfl|⟨h1,h2,h3⟩)
        · exact ⟨hn, by omega,h⟩
        · exact ⟨h1,by omega,h3⟩
    rw [he, card_insert_of_notMem (by simp [fires_mem]), if_pos h]
  · have he : fires p (n+1) = fires p n := by
      ext x
      rw [fires_mem, fires_mem]
      by_cases he : x = n
      · simp [he,h]
      · have e : x < n+1 ↔ x < n := by omega
        rw [e]
    rw [he, if_neg h, add_zero]

theorem multi_count (f : ℕ → ℕ) (s : Finset ℕ) {d m : ℕ} (hd : 0 < d)
    (hf : Set.InjOn f s) (hh : ∀ x ∈ s, 0 < f x ∧ f x ≤ m ∧ d ∣ f x) :
    #s * d ≤ m := by
  rw [← Nat.le_div_iff_mul_le hd]
  have hle : #s ≤ #(Icc 1 (m / d)) := by
    apply card_le_card_of_injOn (fun x ↦ f x / d)
    · intro x hx
      obtain ⟨h,h',h''⟩ := hh x hx
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h h'') hd,
        Nat.div_le_div_right h'⟩
    · intro x hx y hy he
      apply hf hx hy
      change f x / d = f y / d at he
      rw [← Nat.div_mul_cancel (hh x hx).2.2, ← Nat.div_mul_cancel (hh y hy).2.2, he]
  simpa using hle

theorem some_fiber {s : Finset ℕ} {t : Finset (Finset ℕ)} {f : ℕ → Finset ℕ}
    (hs : 0 < #s) (ht : 0 < #t) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, #s ≤ #t * #(s.filter fun x ↦ f x = y) := by
  have he : #t • ((#s - 1) / #t) < (#s : ℕ) := by
    rw [smul_eq_mul, mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  obtain ⟨y,hy,h⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to hf he
  simp only [Nat.cast_id] at h
  rw [Nat.div_lt_iff_lt_mul ht] at h
  exact ⟨y,hy,by rw [mul_comm];omega⟩

theorem rare (n p : ℕ) (hbound : ∀ i, 1 ≤ i → i < n → 2 * a i ≤ 3 * n) :
    2 * #(fires p n)^2 * piP (smalls p) ≤ 3 * n^2 * (errP (smalls p))^2 := by
  let s := smalls p
  let F := fires p n
  let f := fun i : ℕ ↦ s.filter fun r ↦ r ∣ i
  have hs : ∀ r ∈ s, Nat.Prime r := fun r hr ↦ (mem_smalls.mp hr).2
  have hi : ∀ i ∈ F, f i ∈ s.powerset :=
    fun i _ ↦ mem_powerset.mpr (filter_subset _ _)
  have hc : #s.powerset = errP s := card_powerset s
  by_cases hf : #F = 0
  · change 2 * #F^2 * piP s ≤ _
    simp [hf]
  obtain ⟨y,hy,hy'⟩ := some_fiber (Nat.pos_of_ne_zero hf)
    (by rw [hc]; unfold errP; positivity) hi
  rw [hc] at hy'
  let G := F.filter fun i ↦ f i = y
  have hb : ∀ t ∈ y, Nat.Prime t := fun t ht ↦ hs t (mem_powerset.mp hy ht)
  have hc' : ∀ t ∈ s \ y, Nat.Prime t := fun t ht ↦ hs t (mem_sdiff.mp ht).1
  have h1 : #G * piP y ≤ n := by
    apply multi_count id G (piP_pos hb) (Set.injOn_id _)
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    obtain ⟨hi1,hi2,_⟩ := fires_mem.mp h
    refine ⟨by simpa using (show 0 < i by omega),hi2.le,piP_dvd hb ?_⟩
    intro r hr
    rw [← h'] at hr
    exact (mem_filter.mp hr).2
  have h2 : #G * piP (s \ y) ≤ 3*n / 2 := by
    apply multi_count (fun i ↦ a (i-1)) G (piP_pos hc')
    · intro i hi j hj h
      have hi' := (fires_mem.mp (mem_filter.mp hi).1).1
      have hj' := (fires_mem.mp (mem_filter.mp hj).1).1
      have := injective (i:=i-1) (j:=j-1) (by omega) (by omega) h
      omega
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    obtain ⟨hi1,hi2,hi3⟩ := fires_mem.mp h
    refine ⟨positive _ (by omega),by have := hbound (i-1) (by omega) (by omega); omega,
      piP_dvd hc' ?_⟩
    intro r hr
    obtain ⟨hr1,hr2⟩ := mem_sdiff.mp hr
    obtain ⟨hr3,hr4⟩ := mem_smalls.mp hr1
    refine (hr4.dvd_mul.mp (smaller hr4 (hr3.trans_le hi3))).resolve_left ?_
    intro hd
    exact hr2 (h' ▸ (show r ∈ f i from mem_filter.mpr ⟨hr1,hd⟩))
  have hxy : piP (s \ y) * piP y = piP s := prod_sdiff (mem_powerset.mp hy)
  have h2' : 2 * (#G * piP (s \ y)) ≤ 3*n := by omega
  have h3 : 2 * #G^2 * piP s ≤ 3*n^2 := by
    rw [← hxy]
    nlinarith only [Nat.mul_le_mul h2' h1]
  change 2 * #F^2 * piP s ≤ 3 * n^2 * (errP s)^2
  calc
    _ ≤ 2 * (errP s * #G)^2 * piP s := by gcongr
    _ = (2 * #G^2 * piP s) * (errP s)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

end
end Original369

end

/- An upper bound for the value selected at every large gate. -/
section

open Finset OMA.S_oeis_a369272
namespace Original369

theorem totient_gap {p : ℕ} (hp : p.Prime) (hn : 41 ≤ p) :
    5 * (errP (smalls p))^2 * piP (smalls p) * p^2 < (phiP (smalls p))^2 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases eq_or_lt_of_le hn with he | he
    · subst p; decide +kernel
    have h41 : 41 ∈ smalls p := mem_smalls.mpr ⟨he, by decide⟩
    let q := (smalls p).max' ⟨41,h41⟩
    obtain ⟨hq,hqp⟩ := mem_smalls.mp (show q ∈ smalls p from max'_mem _ _)
    have h41q : 41 ≤ q := le_max' _ _ h41
    have h2 : p ≤ 2*q := by
      obtain ⟨r,hr,hqr,hrq⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
      by_contra! h
      exact hqr.not_ge (le_max' (smalls p) _ (mem_smalls.mpr ⟨by omega,hr⟩))
    have hs : smalls p = insert q (smalls q) := by
      ext x
      constructor
      · intro hx
        exact mem_insert.mpr ((eq_or_lt_of_le (le_max' (smalls p) x hx)).imp id
          (fun he ↦ mem_smalls.mpr ⟨he,(mem_smalls.mp hx).2⟩))
      · rw [mem_insert]
        rintro (rfl | hx)
        · exact mem_smalls.mpr ⟨hq,hqp⟩
        · exact mem_smalls.mpr ⟨(mem_smalls.mp hx).1.trans hq,(mem_smalls.mp hx).2⟩
    have hq' : q ∉ smalls q := by simp [mem_smalls]
    have he' : errP (smalls p) = 2 * errP (smalls q) := by
      rw [hs, errP, card_insert_of_notMem hq', pow_succ', errP]
    have hr : piP (smalls p) = q * piP (smalls q) := by rw [hs]; exact prod_insert hq'
    have ht : phiP (smalls p) = (q-1) * phiP (smalls q) := by rw [hs]; exact prod_insert hq'
    rw [he', hr, ht]
    have hsq : 16*q ≤ (q-1)^2 := by
      have : q = q-1 + 1 := by omega
      nlinarith [show 40 ≤ q-1 by omega]
    calc
      _ ≤ 5 * (2 * errP (smalls q))^2 * (q * piP (smalls q)) * (2*q)^2 := by gcongr
      _ = 16*q * (5 * (errP (smalls q))^2 * piP (smalls q) * q^2) := by ring
      _ < 16*q * (phiP (smalls q))^2 :=
          Nat.mul_lt_mul_of_pos_left (ih q hq hqp h41q) (by omega)
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hsq

theorem two_sq (x y : ℕ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
  rcases le_total x y with h | h
  · have e : x+(y-x) = y := Nat.add_sub_of_le h
    nlinarith
  · have e : y+(x-y) = x := Nat.add_sub_of_le h
    nlinarith

theorem estimate {p P H t D n : ℕ} (hn : 0 < n) (_hP : 0 < P)
    (large : 5 * D^2 * P * p^2 < t^2)
    (prod : 2 * P ≤ 3 * n^2)
    (many : 2 * H^2 * P ≤ 3 * n^2 * D^2) :
    (H+D) * (8*p) * P < 9*n*t := by
  have h : (H+D)^2 * P ≤ 6 * n^2 * D^2 := by
    refine le_trans (Nat.mul_le_mul_right P (two_sq H D)) ?_
    nlinarith only [many, Nat.mul_le_mul_right (D^2) prod]
  have hsq : ((H+D)*(8*p)*P)^2 < (9*n*t)^2 := by
    calc
      _ = 64 * p^2 * P * ((H+D)^2 * P) := by ring
      _ ≤ 64 * p^2 * P * (6 * n^2 * D^2) := Nat.mul_le_mul_left _ h
      _ ≤ 81 * n^2 * (5 * D^2 * P * p^2) := by ring_nf; gcongr; norm_num
      _ < 81 * n^2 * t^2 := Nat.mul_lt_mul_of_pos_left large (by positivity)
      _ = _ := by ring
  exact lt_of_not_ge (fun hh ↦ hsq.not_ge (Nat.pow_le_pow_left hh 2))

noncomputable section

theorem no_bag {n p b : ℕ} (hn : 2 ≤ n) (hp : pr n = p) (hb : b ≤ p)
    (hi : 9*n < 8*a n) :
    #(bag (smalls b) (8*p) (9*n)) ≤ #(fires b n) := by
  have hpp := hp ▸ (prime_info hn).1
  have hpos := (show p.Prime from hpp).pos
  let S := bag (smalls b) (8*p) (9*n)
  have ex : ∀ k ∈ S, ∃ i, i ∈ fires b n ∧ a i = p*k := by
    intro k hk
    obtain ⟨hk',hk'',hcop⟩ := (mem_bag (by positivity : 0 < 8*p)).mp hk
    have hlt : p*k < a n := by rw [mul_assoc] at hk''; omega
    have hmem : p*k ∈ past n := by
      by_contra hu
      exact hlt.not_ge (least hn (Nat.mul_pos hpos hk') hu (hp ▸ dvd_mul_right p k))
    obtain ⟨i, hi1, hi2, ha⟩ := (past_mem hn).mp hmem
    have h2 : 2 ≤ i := by
      by_contra! hh
      rw [show i=1 by omega, show a 1=1 by rfl] at ha
      have := Nat.le_mul_of_pos_right p hk'
      have := (show p.Prime from hpp).two_le
      omega
    refine ⟨i,fires_mem.mpr ⟨h2,hi2,?_⟩,ha⟩
    by_contra! hl
    have hd := (next_spec h2).2
    rw [ha] at hd
    have hr := (prime_info h2).1
    rcases hr.dvd_mul.mp hd with hd | hd
    · have := (Nat.prime_dvd_prime_iff_eq hr hpp).mp hd; omega
    · exact hcop _ (mem_smalls.mpr ⟨hl,hr⟩) hd
  choose! f hf using ex
  apply card_le_card_of_injOn f
  · exact fun k hk ↦ (hf k hk).1
  · intro k hk l hl he
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← (hf k hk).2, ← (hf l hl).2, he]

theorem high_small {n : ℕ} (hn : 50001 ≤ n) (hp : 13 ≤ pr n)
    (hbound : ∀ i, 1 ≤ i → i < n → 2 * a i ≤ 3*n)
    (h13 : 120 * #(fires 13 n) ≤ n) (h17 : 175 * (#(fires 17 n) + 64) ≤ n) :
    8*a n ≤ 9*n := by
  set p := pr n with he
  have h2 : 2 ≤ n := by omega
  have hpp : p.Prime := (prime_info h2).1
  by_contra! hi
  have hs (b : ℕ) (hb : b ≤ p) :
      9*n * phiP (smalls b) ≤ (#(fires b n) + errP (smalls b)) * (8*p) * piP (smalls b) := by
    refine le_trans (sieve (smalls b) (8*p) (9*n) (by have := hpp.pos; positivity)
      (fun _ h ↦ (mem_smalls.mp h).2)).1 ?_
    have hu := no_bag h2 he.symm hb hi
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu _))
  by_cases hl : 41 ≤ p
  · have hpr : 2 * piP (smalls p) ≤ 3*n^2 := by
      have hd : piP (smalls p) ∣ n * a (n-1) := by
        apply piP_dvd (fun t ht ↦ (mem_smalls.mp ht).2)
        exact fun t ht ↦ smaller (mem_smalls.mp ht).2 (mem_smalls.mp ht).1
      have h0 := Nat.le_of_dvd (Nat.mul_pos (by omega)
        (positive _ (by omega : 0 < n-1))) hd
      nlinarith only [h0, Nat.mul_le_mul_left n (hbound (n-1) (by omega) (by omega))]
    exact (estimate (p:=p) (by omega : 0<n) (piP_pos fun _ h ↦ (mem_smalls.mp h).2)
      (totient_gap hpp hl) hpr (rare n p hbound)).not_ge (hs p le_rfl)
  have hcases : p = 13 ∨ (17 ≤ p ∧ p ≤ 37) := by
    have : ∀ j < 41, Nat.Prime j → 13 ≤ j → j = 13 ∨ (17 ≤ j ∧ j ≤ 37) := by decide
    exact this p (by omega) hpp hp
  rcases hcases with he'|⟨hle,hge⟩
  · have h := hs 13 hp
    rw [show phiP (smalls 13) = 480 by decide +kernel,
      show errP (smalls 13) = 32 by decide +kernel,
      show piP (smalls 13) = 2310 by decide +kernel, he'] at h
    omega
  · have h := hs 17 hle
    rw [show phiP (smalls 17) = 5760 by decide +kernel,
      show errP (smalls 17) = 64 by decide +kernel,
      show piP (smalls 17) = 30030 by decide +kernel] at h
    have hm := Nat.mul_le_mul_right 30030 (Nat.mul_le_mul_left (#(fires 17 n)+64)
      (Nat.mul_le_mul_left 8 hge))
    omega

end
end Original369

end

/- Reduced transition on five frontiers. -/
section

namespace Wheel369

/-- Before index n, the five entries are the last multiples chosen using each
small prime. The value 1 in z stands for a preceding term coprime to 2310.
Zero signals failure, including any exhaustion of a bounded search. -/
structure W where
  n : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  z : ℕ
  h : ℕ
  j : ℕ
  deriving Repr, DecidableEq

def dv (x p : ℕ) : Bool := Nat.beq (Nat.mod x p) 0
def cut (x p f : ℕ) : Bool := Nat.ble x f && dv x p

def seek (skip : ℕ → Bool) (p x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => match skip x with
    | false => x
    | true => seek skip p (Nat.add x p) m

def gtest (b c d x : ℕ) : Bool := cut x 3 b || cut x 5 c || cut x 7 d
def htest (a e x : ℕ) : Bool := dv x 3 || dv x 5 || dv x 7 || cut x 2 a || cut x 11 e

inductive Gate
  | f2 | f3 | f5 | f7 | f11 | big
  deriving Repr, DecidableEq

def scan (v : ℕ) : Gate :=
  match dv v 2 with
  | false => .f2
  | true => match dv v 3 with
    | false => .f3
    | true => match dv v 5 with
      | false => .f5
      | true => match dv v 7 with
        | false => .f7
        | true => match dv v 11 with
          | false => .f11
          | true => .big

def step (s : W) : W :=
  let v := Nat.mul s.n s.z
  let n := Nat.add s.n 1
  let g := gtest s.b s.c s.d
  let h := htest s.a s.e
  match scan v with
  | .f2 =>
    let y := seek h 2 (Nat.add s.a 2) 16
    ⟨n,y,s.b,s.c,s.d,s.e,y,s.h,s.j⟩
  | .f3 =>
    let y := seek g 3 (Nat.add s.b 3) 16
    ⟨n,s.a,y,s.c,s.d,s.e,y,s.h,s.j⟩
  | .f5 =>
    let y := seek g 5 (Nat.add s.c 5) 16
    ⟨n,s.a,s.b,y,s.d,s.e,y,s.h,s.j⟩
  | .f7 =>
    let y := seek g 7 (Nat.add s.d 7) 16
    ⟨n,s.a,s.b,s.c,y,s.e,y,s.h,s.j⟩
  | .f11 =>
    let y := seek h 11 (Nat.add s.e 11) 16
    ⟨n,s.a,s.b,s.c,s.d,y,y,s.h,s.j⟩
  | .big =>
    let y := match Nat.ble s.z 1 with
      | true => 0
      | false => 1
    let j := match dv v 13 with
      | true => Nat.add s.j 1
      | false => s.j
    ⟨n,s.a,s.b,s.c,s.d,s.e,y,Nat.add s.h 1,j⟩

def run (s : W) : ℕ → W
  | 0 => s
  | k + 1 => run (step s) k

def weq (s t : W) : Bool :=
  Nat.beq s.n t.n && Nat.beq s.a t.a && Nat.beq s.b t.b && Nat.beq s.c t.c &&
  Nat.beq s.d t.d && Nat.beq s.e t.e && Nat.beq s.z t.z &&
  Nat.beq s.h t.h && Nat.beq s.j t.j

def first : W := ⟨50001,59936,63873,63890,63847,60016,63847,376,60⟩
def second : W := ⟨2217600,2659064,2834544,2834655,2834524,2659063,2834655,15786,2332⟩
def third : W := ⟨3236310,3878744,4137384,4137495,4137364,3878743,4137495,23112,3376⟩

end Wheel369

end

/- Extending endpoint checks to every intermediate step. -/
section

namespace Wheel369

theorem weq_iff {s t : W} : weq s t = true ↔ s = t := by
  cases s
  cases t
  simp [weq, Nat.beq_eq, and_assoc]

theorem seek_ge {g : ℕ → Bool} {p x k : ℕ} (h : 0 < seek g p x k) :
    x ≤ seek g p x k := by
  induction k generalizing x with
  | zero => simp [seek] at h
  | succ k ih =>
    rw [seek] at *
    cases e : g x <;> simp only [e] at *
    · exact le_rfl
    · exact le_trans (Nat.le_add_right x p) (ih h)

theorem step_n (s : W) : (step s).n = s.n + 1 := by
  cases he : scan (Nat.mul s.n s.z) <;> simp only [step, he, Nat.add_eq]

theorem step_live {s : W} (h : 0 < (step s).z) : 0 < s.z := by
  by_contra! h'
  have hz : s.z = 0 := by omega
  simp [step, hz, Nat.mul_eq, scan, dv] at h

def Inc (s t : W) : Prop :=
  s.a ≤ t.a ∧ s.b ≤ t.b ∧ s.c ≤ t.c ∧ s.d ≤ t.d ∧ s.e ≤ t.e ∧ s.h ≤ t.h ∧ s.j ≤ t.j

theorem inc_refl (s : W) : Inc s s := by simp [Inc]

theorem Inc.trans {s t u : W} (h : Inc s t) (j : Inc t u) : Inc s u := by
  unfold Inc at *
  omega

theorem step_inc {s : W} (h : 0 < (step s).z) : Inc s (step s) := by
  cases he : scan (Nat.mul s.n s.z) <;>
    simp only [step, he, Inc, Nat.le_refl, true_and, and_true] at h ⊢
  all_goals first
    | exact le_trans (Nat.le_add_right _ _) (seek_ge h)
    | split <;> simp [Nat.add_eq]

theorem run_add (s : W) (i j : ℕ) : run s (i + j) = run (run s i) j := by
  induction i generalizing s with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add, run, run, ih]

theorem run_n (s : W) (k : ℕ) : (run s k).n = s.n + k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [run, ih, step_n]; omega

theorem run_mono {s : W} {k : ℕ} (h : 0 < (run s k).z) :
    0 < s.z ∧ Inc s (run s k) := by
  induction k generalizing s with
  | zero => exact ⟨h, inc_refl s⟩
  | succ k ih =>
    rw [run] at *
    obtain ⟨hz, hm⟩ := ih h
    exact ⟨step_live hz, (step_inc hz).trans hm⟩

def Room (s t : W) : Prop :=
  9 * t.n < 8 * s.a ∧ 9 * t.n < 8 * s.e ∧
  t.a < s.b ∧ t.a < s.c ∧ t.a < s.d ∧ t.e < s.b ∧ t.e < s.c ∧ t.e < s.d ∧
  2 * t.b + 3 ≤ 3 * s.n ∧ 2 * t.c + 3 ≤ 3 * s.n ∧ 2 * t.d + 3 ≤ 3 * s.n ∧
  120 * t.h ≤ s.n ∧ 175 * (t.j + 64) ≤ s.n

instance (s t : W) : Decidable (Room s t) := by unfold Room; infer_instance

def Valid (s : W) := 0 < s.z ∧ Room s s

def Path (s t : W) : Prop :=
  s.n ≤ t.n ∧ run s (t.n - s.n) = t ∧
    ∀ k ≤ t.n - s.n, Valid (run s k)

theorem part {s t : W} (h : weq (run s (t.n - s.n)) t = true)
    (hl : 0 < t.z) (b : Room s t) : Path s t := by
  have he := weq_iff.mp h
  have hn := run_n s (t.n - s.n)
  rw [he] at hn
  refine ⟨by omega, he, ?_⟩
  intro k hk
  have hf : run (run s k) (t.n - s.n - k) = t := by
    rw [← run_add, Nat.add_sub_of_le hk, he]
  have hr := run_mono (s := run s k) (k := t.n - s.n - k) (by rwa [hf])
  rw [hf] at hr
  have hr' := (run_mono hr.1).2
  have hnk := run_n s k
  have hl' := hr.2
  refine ⟨hr.1, ?_⟩
  unfold Room at *
  unfold Inc at hr' hl'
  omega

theorem Path.join {s t u : W} (h : Path s t) (g : Path t u) : Path s u := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨d, e, f⟩ := g
  refine ⟨by omega, ?_, ?_⟩
  · rw [show u.n - s.n = t.n - s.n + (u.n - t.n) by omega, run_add, b, e]
  · intro k hk
    by_cases l : k ≤ t.n - s.n
    · exact c k l
    rw [show k = t.n - s.n + (k - (t.n - s.n)) by omega, run_add, b]
    apply f
    omega

end Wheel369

end

/- Correctness of a bounded search and its divisibility tests. -/
section

open OMA.S_oeis_a369272 Original369

namespace Wheel369

theorem dv_iff {x p : ℕ} : dv x p = true ↔ p ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]
  exact Iff.of_eq Nat.beq_eq

theorem cut_iff {x p f : ℕ} : cut x p f = true ↔ x ≤ f ∧ p ∣ x := by
  rw [cut, Bool.and_eq_true, Nat.ble_eq, dv_iff]

theorem seek_ok {g : ℕ → Bool} {p x k : ℕ} (hy : 0 < seek g p x k) (hx : p ∣ x) :
    x ≤ seek g p x k ∧ p ∣ seek g p x k ∧ g (seek g p x k) = false ∧
      ∀ u, x ≤ u → u < seek g p x k → p ∣ u → g u = true := by
  induction k generalizing x with
  | zero => simp [seek] at hy
  | succ k ih =>
    rw [seek] at *
    cases hg : g x <;> simp only [hg] at hy ⊢
    · exact ⟨le_rfl,hx,trivial,fun _ h h' _ ↦ False.elim (h'.not_ge h)⟩
    obtain ⟨hl,hd,hg',hu⟩ := ih hy (dvd_add hx (dvd_refl p))
    refine ⟨le_trans (Nat.le_add_right _ _) hl,hd,hg',?_⟩
    intro u h h' hdiv
    rcases eq_or_lt_of_le h with rfl | h
    · exact hg
    have hle := Nat.le_of_dvd (by omega : 0 < u-x) (Nat.dvd_sub hdiv hx)
    exact hu u (by rw [Nat.add_eq]; omega) h' hdiv

theorem pick {g : ℕ → Bool} {p f k n y : ℕ}
    (hn : 2 ≤ n) (hp : pr n = p) (hd : p ∣ f)
    (he : y = seek g p (f+p) k) (hy : 0 < y)
    (hfull : ∀ x, 0 < x → p ∣ x → x ≤ f → x ∈ past n)
    (htest : ∀ x, p ∣ x → f < x → x ≤ y → (g x = true ↔ x ∈ past n)) :
    a n = y := by
  subst y
  have hpp : Nat.Prime p := hp ▸ (prime_info hn).1
  obtain ⟨hl,hd',hg,hu⟩ := seek_ok hy (dvd_add hd (dvd_refl p))
  have hle : f < seek g p (f+p) k :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right hpp.pos) hl
  have hny : seek g p (f+p) k ∉ past n :=
    fun h ↦ Bool.false_ne_true (hg.symm.trans ((htest _ hd' hle le_rfl).2 h))
  have hna := least hn hy hny (hp.symm ▸ hd')
  refine le_antisymm hna (le_of_not_gt fun h ↦ ?_)
  have ha : p ∣ a n := hp ▸ (next_spec hn).2
  have hf : f < a n := lt_of_not_ge fun hh ↦
    (next_spec hn).1 (hfull _ (positive n (by omega)) ha hh)
  have hle' := Nat.le_of_dvd (by omega : 0 < a n - f) (Nat.dvd_sub ha hd)
  exact (next_spec hn).1 ((htest _ ha hf hna).1 (hu _ (by omega) h ha))

theorem updated {n p y x : ℕ} (hn : 2 ≤ n) (hp : pr n = p) (he : a n = y)
    (hx : 0 < x) :
    x ∈ past (n+1) ↔ x ∈ past n ∨ (x ≤ y ∧ p ∣ x) := by
  rw [past_step hn, Finset.mem_insert]
  constructor
  · rintro (rfl|h)
    · exact .inr ⟨he.le,hp ▸ (next_spec hn).2⟩
    · exact .inl h
  · rintro (h|⟨h,h'⟩)
    · exact .inr h
    by_cases h0 : x ∈ past n
    · exact .inr h0
    exact .inl (by have := least hn hx h0 (hp.symm ▸ h'); omega)

def Small (x : ℕ) : Prop := 2 ∣ x ∨ 3 ∣ x ∨ 5 ∣ x ∨ 7 ∣ x ∨ 11 ∣ x

def Pattern (n z : ℕ) : Prop := z = a (n-1) ∨ (z = 1 ∧ ¬ Small (a (n-1)))

theorem scan_spec {n z : ℕ} (hn : 2 ≤ n) (hz : Pattern n z) :
    match scan (Nat.mul n z) with
    | .f2 => pr n = 2
    | .f3 => pr n = 3
    | .f5 => pr n = 5
    | .f7 => pr n = 7
    | .f11 => pr n = 11
    | .big => 13 ≤ pr n := by
  have eq (p : ℕ) (hp : p.Prime) (ht : p ≤ 11) :
      dv (Nat.mul n z) p = true ↔ p ∣ n*a (n-1) := by
    rw [dv_iff, Nat.mul_eq]
    rcases hz with rfl|⟨rfl,h⟩
    · simp
    rw [mul_one, hp.dvd_mul]
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      exact (by decide : ∀ r < 12, Nat.Prime r →
        r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11) p (by omega) hp
    rcases this with rfl|rfl|rfl|rfl|rfl <;> unfold Small at h <;> tauto
  have info := prime_info hn
  have alt : pr n = 2 ∨ pr n = 3 ∨ pr n = 5 ∨ pr n = 7 ∨ pr n = 11 ∨ 13 ≤ pr n := by
    by_cases h : 13 ≤ pr n
    · tauto
    have h' : ∀ r < 13, Nat.Prime r →
        r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ 13 ≤ r := by decide
    exact h' _ (by omega) info.1
  have f (p : ℕ) (hp : p.Prime) (ht : p ≤ 11) :
      (dv (Nat.mul n z) p = false → pr n ≤ p) ∧
      (dv (Nat.mul n z) p = true → pr n ≠ p) := by
    constructor
    · intro h
      apply pr_le hp
      rw [← eq p hp ht, h]
      simp
    · intro h he
      apply info.2
      rw [he]
      exact (eq p hp ht).mp h
  have h2 := f 2 (by decide) (by decide)
  have h3 := f 3 (by decide) (by decide)
  have h5 := f 5 (by decide) (by decide)
  have h7 := f 7 (by decide) (by decide)
  have h11 := f 11 (by decide) (by decide)
  unfold scan
  split
  all_goals grind

end Wheel369

end

/- Exact transitions for the initial segment. -/
section

open Original369 OMA.S_oeis_a369272
namespace Wheel369
namespace Start

structure E where
  n : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  i : ℕ
  z : ℕ
  h : ℕ
  j : ℕ
  deriving Repr, DecidableEq

def mark (s : E) (x : ℕ) : Bool :=
  cut x 2 s.a || cut x 3 s.b || cut x 5 s.c ||
  cut x 7 s.d || cut x 11 s.e || cut x 13 s.f ||
  cut x 17 s.g || cut x 19 s.i
def which (v : ℕ) : ℕ :=
  match scan v with
  | .f2 => 2
  | .f3 => 3
  | .f5 => 5
  | .f7 => 7
  | .f11 => 11
  | .big => match dv v 13 with
    | false => 13
    | true => match dv v 17 with
      | false => 17
      | true => match dv v 19 with
        | false => 19
        | true => 0

def front (s : E) (p : ℕ) : ℕ :=
  match p with
  | 2 => s.a
  | 3 => s.b
  | 5 => s.c
  | 7 => s.d
  | 11 => s.e
  | 13 => s.f
  | 17 => s.g
  | 19 => s.i
  | _ => 0

def put (s : E) (p y : ℕ) : E :=
  let t := Nat.add s.n 1
  match p with
  | 2 => ⟨t,y,s.b,s.c,s.d,s.e,s.f,s.g,s.i,y,s.h,s.j⟩
  | 3 => ⟨t,s.a,y,s.c,s.d,s.e,s.f,s.g,s.i,y,s.h,s.j⟩
  | 5 => ⟨t,s.a,s.b,y,s.d,s.e,s.f,s.g,s.i,y,s.h,s.j⟩
  | 7 => ⟨t,s.a,s.b,s.c,y,s.e,s.f,s.g,s.i,y,s.h,s.j⟩
  | 11 => ⟨t,s.a,s.b,s.c,s.d,y,s.f,s.g,s.i,y,s.h,s.j⟩
  | 13 => ⟨t,s.a,s.b,s.c,s.d,s.e,y,s.g,s.i,y,Nat.add s.h 1,s.j⟩
  | 17 => ⟨t,s.a,s.b,s.c,s.d,s.e,s.f,y,s.i,y,Nat.add s.h 1,Nat.add s.j 1⟩
  | 19 => ⟨t,s.a,s.b,s.c,s.d,s.e,s.f,s.g,y,y,Nat.add s.h 1,Nat.add s.j 1⟩
  | _ => { s with n := t, z := 0 }

def advance (s : E) : E :=
  let p := which (Nat.mul s.n s.z)
  put s p (seek (mark s) p (Nat.add (front s p) p) 64)

def moves (s : E) : ℕ → E
  | 0 => s
  | k+1 => moves (advance s) k

def eqb (s t : E) : Bool :=
  Nat.beq s.n t.n && Nat.beq s.a t.a && Nat.beq s.b t.b &&
  Nat.beq s.c t.c && Nat.beq s.d t.d && Nat.beq s.e t.e &&
  Nat.beq s.f t.f && Nat.beq s.g t.g && Nat.beq s.i t.i &&
  Nat.beq s.z t.z && Nat.beq s.h t.h && Nat.beq s.j t.j
def init : E := ⟨2,0,0,0,0,0,0,0,0,1,0,0⟩
def last : E := ⟨50001,59936,63873,63890,63847,60016,19513,4607,779,63847,376,60⟩
theorem eqb_iff {s t : E} : eqb s t = true ↔ s = t := by
  cases s
  cases t
  simp [eqb, Nat.beq_eq, and_assoc]

theorem moves_add (s : E) (i j : ℕ) :
    moves s (i+j) = moves (moves s i) j := by
  induction i generalizing s with
  | zero => simp [moves]
  | succ i ih => rw [Nat.succ_add, moves, moves, ih]

end Start
end Wheel369

end

/- Certificates for the first 50,000 terms. -/
section

namespace Wheel369.Start
def state1250 : E := ⟨1251,1502,1599,1605,1603,1441,247,17,0,1599,7,1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check1250 : moves init 1249 = state1250 :=
  eqb_iff.mp (by decide +kernel)
def state2500 : E := ⟨2501,3002,3177,3195,3192,2959,923,391,0,3177,22,4⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check2500 : moves state1250 1250 = state2500 :=
  eqb_iff.mp (by decide +kernel)
def state3750 : E := ⟨3751,4538,4773,4785,4774,4433,1027,527,0,4774,26,6⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check3750 : moves state2500 1250 = state3750 :=
  eqb_iff.mp (by decide +kernel)
def state5000 : E := ⟨5001,6046,6351,6390,6342,6061,1469,731,0,6351,37,9⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check5000 : moves state3750 1250 = state5000 :=
  eqb_iff.mp (by decide +kernel)
def state6250 : E := ⟨6251,7516,7959,7995,7938,7568,2171,799,0,7959,47,10⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check6250 : moves state5000 1250 = state6250 :=
  eqb_iff.mp (by decide +kernel)
def state7500 : E := ⟨7501,9022,9543,9600,9548,9031,2873,901,0,9548,58,11⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check7500 : moves state6250 1250 = state7500 :=
  eqb_iff.mp (by decide +kernel)
def state8750 : E := ⟨8751,10516,11133,11190,11172,10483,3263,1037,0,10483,68,13⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check8750 : moves state7500 1250 = state8750 :=
  eqb_iff.mp (by decide +kernel)
def state10000 : E := ⟨10001,12016,12762,12765,12761,11869,3757,1037,19,12762,77,14⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check10000 : moves state8750 1250 = state10000 :=
  eqb_iff.mp (by decide +kernel)
def state11250 : E := ⟨11251,13568,14322,14330,14329,13541,4511,1207,19,14329,89,16⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check11250 : moves state10000 1250 = state11250 :=
  eqb_iff.mp (by decide +kernel)
def state12500 : E := ⟨12501,15014,15942,15965,15939,14971,5057,1207,19,15942,99,16⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check12500 : moves state11250 1250 = state12500 :=
  eqb_iff.mp (by decide +kernel)
def state13750 : E := ⟨13751,16484,17547,17570,17549,16489,5603,1241,19,17547,108,17⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check13750 : moves state12500 1250 = state13750 :=
  eqb_iff.mp (by decide +kernel)
def state15000 : E := ⟨15001,18016,19128,19165,19117,18007,6071,1241,19,19117,117,17⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check15000 : moves state13750 1250 = state15000 :=
  eqb_iff.mp (by decide +kernel)
def state16250 : E := ⟨16251,19514,20718,20785,20713,19492,6409,1411,19,20718,124,19⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check16250 : moves state15000 1250 = state16250 :=
  eqb_iff.mp (by decide +kernel)
def state17500 : E := ⟨17501,21044,22311,22340,22288,21076,7111,1411,361,22311,135,20⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check17500 : moves state16250 1250 = state17500 :=
  eqb_iff.mp (by decide +kernel)
def state18750 : E := ⟨18751,22558,23901,23935,23912,22583,7319,1649,437,23912,142,23⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check18750 : moves state17500 1250 = state18750 :=
  eqb_iff.mp (by decide +kernel)
def state20000 : E := ⟨20001,24082,25497,25515,25494,24079,7787,1717,437,25497,150,24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check20000 : moves state18750 1250 = state20000 :=
  eqb_iff.mp (by decide +kernel)
def state21250 : E := ⟨21251,25574,27093,27115,27076,25663,8047,1819,437,27093,158,26⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check21250 : moves state20000 1250 = state21250 :=
  eqb_iff.mp (by decide +kernel)
def state22500 : E := ⟨22501,27088,28692,28695,28693,27071,8593,1853,551,28693,168,28⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check22500 : moves state21250 1250 = state22500 :=
  eqb_iff.mp (by decide +kernel)
def state23750 : E := ⟨23751,28582,30279,30300,30282,28622,9139,2159,551,28622,179,30⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check23750 : moves state22500 1250 = state23750 :=
  eqb_iff.mp (by decide +kernel)
def state25000 : E := ⟨25001,30118,31872,31895,31864,30041,9451,2227,551,31872,184,31⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check25000 : moves state23750 1250 = state25000 :=
  eqb_iff.mp (by decide +kernel)
def state26250 : E := ⟨26251,31646,33429,33500,33432,31603,10231,2329,551,31603,197,32⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check26250 : moves state25000 1250 = state26250 :=
  eqb_iff.mp (by decide +kernel)
def state27500 : E := ⟨27501,33134,35022,35120,35014,33077,10751,2363,551,35014,207,33⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check27500 : moves state26250 1250 = state27500 :=
  eqb_iff.mp (by decide +kernel)
def state28750 : E := ⟨28751,34634,36627,36685,36624,34639,11453,2533,551,36627,219,34⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check28750 : moves state27500 1250 = state28750 :=
  eqb_iff.mp (by decide +kernel)
def state30000 : E := ⟨30001,36152,38241,38250,38234,36157,11791,2533,551,36157,225,34⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check30000 : moves state28750 1250 = state30000 :=
  eqb_iff.mp (by decide +kernel)
def state31250 : E := ⟨31251,37666,39831,39840,39816,37631,12311,2567,551,39831,234,35⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check31250 : moves state30000 1250 = state31250 :=
  eqb_iff.mp (by decide +kernel)
def state32500 : E := ⟨32501,39142,41424,41445,41419,39083,13117,2771,551,41424,249,37⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check32500 : moves state31250 1250 = state32500 :=
  eqb_iff.mp (by decide +kernel)
def state33750 : E := ⟨33751,40624,43026,43040,43022,40601,13663,2839,551,43022,260,38⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check33750 : moves state32500 1250 = state33750 :=
  eqb_iff.mp (by decide +kernel)
def state35000 : E := ⟨35001,42122,44628,44645,44618,42097,14053,2941,551,42097,267,39⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check35000 : moves state33750 1250 = state35000 :=
  eqb_iff.mp (by decide +kernel)
def state36250 : E := ⟨36251,43622,46209,46275,46207,43538,14521,3077,551,46209,276,41⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check36250 : moves state35000 1250 = state36250 :=
  eqb_iff.mp (by decide +kernel)
def state37500 : E := ⟨37501,45104,47802,47890,47803,45067,15041,3077,589,47803,285,42⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check37500 : moves state36250 1250 = state37500 :=
  eqb_iff.mp (by decide +kernel)
def state38750 : E := ⟨38751,46562,49431,49500,49427,46486,15613,3077,589,49431,293,42⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check38750 : moves state37500 1250 = state38750 :=
  eqb_iff.mp (by decide +kernel)
def state40000 : E := ⟨40001,48086,51033,51065,51037,48037,15977,3281,589,51033,301,44⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check40000 : moves state38750 1250 = state40000 :=
  eqb_iff.mp (by decide +kernel)
def state41250 : E := ⟨41251,49568,52608,52670,52633,49643,16549,3587,589,52633,313,47⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check41250 : moves state40000 1250 = state41250 :=
  eqb_iff.mp (by decide +kernel)
def state42500 : E := ⟨42501,51034,54246,54270,54257,50963,16913,3791,703,54246,322,49⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check42500 : moves state41250 1250 = state42500 :=
  eqb_iff.mp (by decide +kernel)
def state43750 : E := ⟨43751,52496,55851,55895,55853,52481,17537,3791,703,55851,332,49⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check43750 : moves state42500 1250 = state43750 :=
  eqb_iff.mp (by decide +kernel)
def state45000 : E := ⟨45001,53992,57441,57490,57449,53933,18083,3893,779,57449,344,52⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check45000 : moves state43750 1250 = state45000 :=
  eqb_iff.mp (by decide +kernel)
def state46250 : E := ⟨46251,55502,59037,59075,59052,55451,18629,3893,779,59052,353,52⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check46250 : moves state45000 1250 = state46250 :=
  eqb_iff.mp (by decide +kernel)
def state47500 : E := ⟨47501,56992,60642,60675,60662,56969,18863,4267,779,60642,360,56⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check47500 : moves state46250 1250 = state47500 :=
  eqb_iff.mp (by decide +kernel)
def state48750 : E := ⟨48751,58504,62247,62265,62251,58487,19097,4471,779,62251,366,58⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check48750 : moves state47500 1250 = state48750 :=
  eqb_iff.mp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check50000 : moves state48750 1250 = last :=
  eqb_iff.mp (by decide +kernel)

theorem checked : moves init 49999 = last := by
  rw [show 49999 = 1249 + 48750 by decide, moves_add, check1250]
  rw [show 48750 = 1250 + 47500 by decide, moves_add, check2500]
  rw [show 47500 = 1250 + 46250 by decide, moves_add, check3750]
  rw [show 46250 = 1250 + 45000 by decide, moves_add, check5000]
  rw [show 45000 = 1250 + 43750 by decide, moves_add, check6250]
  rw [show 43750 = 1250 + 42500 by decide, moves_add, check7500]
  rw [show 42500 = 1250 + 41250 by decide, moves_add, check8750]
  rw [show 41250 = 1250 + 40000 by decide, moves_add, check10000]
  rw [show 40000 = 1250 + 38750 by decide, moves_add, check11250]
  rw [show 38750 = 1250 + 37500 by decide, moves_add, check12500]
  rw [show 37500 = 1250 + 36250 by decide, moves_add, check13750]
  rw [show 36250 = 1250 + 35000 by decide, moves_add, check15000]
  rw [show 35000 = 1250 + 33750 by decide, moves_add, check16250]
  rw [show 33750 = 1250 + 32500 by decide, moves_add, check17500]
  rw [show 32500 = 1250 + 31250 by decide, moves_add, check18750]
  rw [show 31250 = 1250 + 30000 by decide, moves_add, check20000]
  rw [show 30000 = 1250 + 28750 by decide, moves_add, check21250]
  rw [show 28750 = 1250 + 27500 by decide, moves_add, check22500]
  rw [show 27500 = 1250 + 26250 by decide, moves_add, check23750]
  rw [show 26250 = 1250 + 25000 by decide, moves_add, check25000]
  rw [show 25000 = 1250 + 23750 by decide, moves_add, check26250]
  rw [show 23750 = 1250 + 22500 by decide, moves_add, check27500]
  rw [show 22500 = 1250 + 21250 by decide, moves_add, check28750]
  rw [show 21250 = 1250 + 20000 by decide, moves_add, check30000]
  rw [show 20000 = 1250 + 18750 by decide, moves_add, check31250]
  rw [show 18750 = 1250 + 17500 by decide, moves_add, check32500]
  rw [show 17500 = 1250 + 16250 by decide, moves_add, check33750]
  rw [show 16250 = 1250 + 15000 by decide, moves_add, check35000]
  rw [show 15000 = 1250 + 13750 by decide, moves_add, check36250]
  rw [show 13750 = 1250 + 12500 by decide, moves_add, check37500]
  rw [show 12500 = 1250 + 11250 by decide, moves_add, check38750]
  rw [show 11250 = 1250 + 10000 by decide, moves_add, check40000]
  rw [show 10000 = 1250 + 8750 by decide, moves_add, check41250]
  rw [show 8750 = 1250 + 7500 by decide, moves_add, check42500]
  rw [show 7500 = 1250 + 6250 by decide, moves_add, check43750]
  rw [show 6250 = 1250 + 5000 by decide, moves_add, check45000]
  rw [show 5000 = 1250 + 3750 by decide, moves_add, check46250]
  rw [show 3750 = 1250 + 2500 by decide, moves_add, check47500]
  rw [show 2500 = 1250 + 1250 by decide, moves_add, check48750]
  exact check50000

end Wheel369.Start

end

/- Proof that these certificates compute the original sequence. -/
section

open Finset Original369 OMA.S_oeis_a369272

namespace Wheel369.Start

def ps : Finset ℕ := {2,3,5,7,11,13,17,19}

theorem ps_mem {p : ℕ} :
    p ∈ ps ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  simp [ps]

theorem ps_ge {p : ℕ} (hp : p ∈ ps) : 2 ≤ p := by rw [ps_mem] at hp; omega

theorem mark_eq (s : E) (x : ℕ) :
    mark s x = true ↔ ∃ p ∈ ps, x ≤ front s p ∧ p ∣ x := by
  simp [ps, mark, cut_iff, front, or_assoc]

theorem which_ok {n : ℕ} (hn : 2 ≤ n) :
    which (Nat.mul n (a (n-1))) = 0 ∨
    which (Nat.mul n (a (n-1))) ∈ ps ∧ which (Nat.mul n (a (n-1))) = pr n := by
  have hs := scan_spec hn (show Pattern n (a (n-1)) from .inl rfl)
  cases he : scan (Nat.mul n (a (n-1))) <;> rw [he] at hs <;> dsimp only at hs <;>
    simp only [which, he, ps_mem] <;> try solve | rw [hs]; decide
  have hpp := prime_info hn
  have cases' : pr n = 13 ∨ pr n = 17 ∨ pr n = 19 ∨ 20 ≤ pr n := by
    by_cases hb : 20 ≤ pr n
    · tauto
    exact (by decide : ∀ r < 20, Nat.Prime r → 13 ≤ r →
      r = 13 ∨ r = 17 ∨ r = 19 ∨ 20 ≤ r) _ (by omega) hpp.1 hs
  have g (p : ℕ) (hp : p.Prime) :
      (dv (Nat.mul n (a (n-1))) p = false → pr n ≤ p) ∧
      (dv (Nat.mul n (a (n-1))) p = true → pr n ≠ p) := by
    constructor
    · intro h
      apply pr_le hp
      rw [← dv_iff, ← Nat.mul_eq, h]
      simp
    · intro h he
      apply hpp.2
      rw [he]
      exact dv_iff.mp h
  have h13 := g 13 (by decide)
  have h17 := g 17 (by decide)
  have h19 := g 19 (by decide)
  grind

theorem put_facts {p : ℕ} (hp : p ∈ ps) (s : E) (y : ℕ) :
    (put s p y).n = s.n+1 ∧ (put s p y).z = y ∧
    (put s p y).h = s.h + (if 13 ≤ p then 1 else 0) ∧
    (put s p y).j = s.j + (if 17 ≤ p then 1 else 0) ∧
    front (put s p y) p = y := by
  rcases ps_mem.mp hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [put, front, Nat.add_eq]

set_option maxHeartbeats 800000 in
theorem put_other {p r : ℕ} (hp : p ∈ ps) (hr : r ∈ ps) (hne : r ≠ p) (s : E) (y : ℕ) :
    front (put s p y) r = front s r := by
  rcases ps_mem.mp hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases ps_mem.mp hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | contradiction

structure Sound (s : E) : Prop where
  start : 2 ≤ s.n
  prev : s.z = a (s.n-1)
  divisor : ∀ p ∈ ps, p ∣ front s p
  used : ∀ x, 1 < x → (mark s x = true ↔ x ∈ past s.n)
  h13 : s.h = #(fires 13 s.n)
  h17 : s.j = #(fires 17 s.n)

theorem init_ok : Sound init := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases ps_mem.mp hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact dvd_zero _
  · intro x hx
    rw [mark_eq]
    have he : past init.n = {1} := by rfl
    rw [he, mem_singleton]
    rw [← mark_eq]
    simp only [mark, cut_iff, Bool.or_eq_true, init]
    omega
  · simp [fires,init]
  · simp [fires,init]

theorem put_ok {s : E} (hs : Sound s) {p : ℕ} (hp : p ∈ ps)
    (he : pr s.n = p) {y : ℕ}
    (hy : y = seek (mark s) p (front s p + p) 64) (hpos : 0 < y) :
    Sound (put s p y) := by
  have hh : a s.n = y := by
    refine pick hs.start he (hs.divisor p hp) hy hpos ?_ ?_
    · intro x hx hd hl
      have hx' := (ps_ge hp).trans (Nat.le_of_dvd hx hd)
      exact (hs.used x hx').1 ((mark_eq _ _).2 ⟨p,hp,hl,hd⟩)
    · intro x hd hf _
      exact hs.used x ((ps_ge hp).trans (Nat.le_of_dvd (by omega) hd))
  obtain ⟨hen,hez,heh,hej,hef⟩ := put_facts hp s y
  have hny : p ∣ y := by rw [← hh,← he]; exact (next_spec hs.start).2
  have hfy : front s p ≤ y := by
    subst y
    exact (Nat.le_add_right _ _).trans
      (seek_ok hpos (dvd_add (hs.divisor p hp) (dvd_refl p))).1
  refine ⟨by rw [hen]; exact Nat.le_succ_of_le hs.start, by simpa [hen,hez] using hh.symm,
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : r=p
    · rwa [h,hef]
    · rw [put_other hp hr h]; exact hs.divisor r hr
  · intro x hx
    rw [hen, updated hs.start he hh (by omega : 0 < x), ← hs.used x hx,
      mark_eq, mark_eq]
    constructor
    · rintro ⟨r,hr,hf,hd⟩
      by_cases h : r=p
      · subst r; rw [hef] at hf;exact .inr ⟨hf,hd⟩
      rw [put_other hp hr h] at hf
      exact .inl ⟨r,hr,hf,hd⟩
    · rintro (⟨r,hr,hf,hd⟩|⟨hf,hd⟩)
      · refine ⟨r,hr,?_,hd⟩
        by_cases h : r=p
        · subst r;rw [hef];exact hf.trans hfy
        · rwa [put_other hp hr h]
      · exact ⟨p,hp,by rwa [hef],hd⟩
  · rw [heh,hen,fire_step _ hs.start,hs.h13,he]
  · rw [hej,hen,fire_step _ hs.start,hs.h17,he]

theorem advance_ok {s : E} (h : Sound s) (hl : 0 < (advance s).z) :
    Sound (advance s) := by
  have hw := which_ok h.start
  rw [← h.prev] at hw
  unfold advance at *
  dsimp only at *
  rcases hw with hw|⟨hw,hp⟩
  · rw [hw] at hl
    exact absurd hl (show ¬0 < (0:ℕ) by decide)
  · refine put_ok h hw hp.symm rfl ?_
    rwa [(put_facts hw _ _).2.1] at hl

theorem alive {s : E} (h : 0 < (advance s).z) : 0 < s.z := by
  by_contra! he
  have hz : s.z = 0 := by omega
  rw [advance, hz, Nat.mul_eq, mul_zero] at h
  exact absurd h (show ¬0 < (0:ℕ) by decide)

theorem moves_ok {s : E} (hs : Sound s) (m : ℕ) (h : 0 < (moves s m).z) :
    Sound (moves s m) := by
  have pos (j : ℕ) (hj : j ≤ m) : 0 < (moves s j).z := by
    have live (t : E) (k : ℕ) (hl : 0 < (moves t k).z) : 0 < t.z := by
      induction k generalizing t with
      | zero => exact hl
      | succ k ih => exact alive (ih _ hl)
    apply live _ (m-j)
    rwa [← moves_add, Nat.add_sub_of_le hj]
  clear h
  induction m with
  | zero => exact hs
  | succ m ih =>
    have h := advance_ok (ih fun j hj ↦ pos j (by omega))
    have hl := pos (m+1) le_rfl
    rw [moves_add] at hl ⊢
    exact h hl

end Wheel369.Start

end

/- Translation of the two families of frontiers. -/
section

namespace Wheel369

def tick : ℕ := 1018710
def slow : ℕ := 1219680
def fast : ℕ := 1302840

def bias (s : W) : ℕ :=
  if s.z ≤ 1 then 0 else if s.z ≤ s.a ∨ s.z ≤ s.e then slow else fast

def lift (k j : ℕ) (s : W) : W :=
  ⟨s.n+tick*k, s.a+slow*k, s.b+fast*k, s.c+fast*k, s.d+fast*k,
    s.e+slow*k, s.z+bias s*k, s.h+7326*k, j⟩

theorem dv_shift {p w : ℕ} (h : p ∣ w) (x : ℕ) :
    dv (x+w) p = dv x p := by
  apply Bool.eq_iff_iff.mpr
  rw [dv_iff, dv_iff, ← Nat.dvd_add_iff_left h]

theorem cut_shift {p w : ℕ} (h : p ∣ w) (x f : ℕ) :
    cut (x+w) p (f+w) = cut x p f := by
  apply Bool.eq_iff_iff.mpr
  rw [cut_iff, cut_iff, add_le_add_iff_right, ← Nat.dvd_add_iff_left h]

theorem g_shift (b c d k x : ℕ) :
    gtest (b+fast*k) (c+fast*k) (d+fast*k) (x+fast*k) = gtest b c d x := by
  unfold gtest
  rw [cut_shift (dvd_mul_of_dvd_left (by decide : 3 ∣ fast) k),
    cut_shift (dvd_mul_of_dvd_left (by decide : 5 ∣ fast) k),
    cut_shift (dvd_mul_of_dvd_left (by decide : 7 ∣ fast) k)]

theorem h_shift (a e k x : ℕ) :
    htest (a+slow*k) (e+slow*k) (x+slow*k) = htest a e x := by
  unfold htest
  rw [cut_shift (dvd_mul_of_dvd_left (by decide : 2 ∣ slow) k),
    cut_shift (dvd_mul_of_dvd_left (by decide : 11 ∣ slow) k),
    dv_shift (dvd_mul_of_dvd_left (by decide : 3 ∣ slow) k),
    dv_shift (dvd_mul_of_dvd_left (by decide : 5 ∣ slow) k),
    dv_shift (dvd_mul_of_dvd_left (by decide : 7 ∣ slow) k)]

theorem seek_shift {g g' : ℕ → Bool} {w : ℕ} (hg : ∀ x, g' (x+w) = g x)
    {p x r : ℕ} (hh : 0 < seek g p x r) :
    seek g' p (x+w) r = seek g p x r + w := by
  induction r generalizing x with
  | zero => simp [seek] at hh
  | succ r ih =>
    rw [seek] at hh
    rw [seek, seek, hg]
    cases h : g x <;> simp only [h] at hh ⊢
    rw [show Nat.add (x+w) p = Nat.add x p+w by simp only [Nat.add_eq];omega]
    exact ih hh

theorem bias_cases (s : W) : bias s = 0 ∨ bias s = slow ∨ bias s = fast := by
  unfold bias
  split_ifs <;> tauto

theorem scan_shift (s : W) (k j : ℕ) :
    scan (Nat.mul (lift k j s).n (lift k j s).z) = scan (Nat.mul s.n s.z) := by
  have hh (p : ℕ) (hp : p ∣ 2310) :
      dv (Nat.mul (lift k j s).n (lift k j s).z) p = dv (Nat.mul s.n s.z) p := by
    have h1 : 2310 ∣ tick*k := dvd_mul_of_dvd_left (by decide) _
    have h2 : 2310 ∣ bias s*k := by
      apply dvd_mul_of_dvd_left
      rcases bias_cases s with h|h|h <;> rw [h] <;> decide
    simp only [lift, Nat.mul_eq]
    rw [add_mul, mul_add, ← dv_shift
      (dvd_mul_of_dvd_right (hp.trans h2) s.n) (s.n*s.z)]
    exact dv_shift (dvd_mul_of_dvd_left (hp.trans h1) _) _
  unfold scan
  rw [hh 2 (by decide),hh 3 (by decide),hh 5 (by decide),
    hh 7 (by decide),hh 11 (by decide)]

def charge (s : W) (k : ℕ) : ℕ :=
  match scan (Nat.mul s.n s.z) with
  | .big => if 13 ∣ (s.n + tick*k) * (s.z + bias s*k) then 1 else 0
  | _ => 0

theorem one_charge (s : W) (k : ℕ) : charge s k + s.h ≤ (step s).h := by
  cases he : scan (Nat.mul s.n s.z) <;> simp only [charge, he, step, Nat.add_eq] <;>
    first | omega | (split;all_goals omega)

theorem no_three (x y d : ℕ) (hd : ¬13 ∣ d) (k : ℕ) :
    ¬ (13 ∣ (x+tick*k)*(y+d*k) ∧ 13 ∣ (x+tick*(k+1))*(y+d*(k+1)) ∧
       13 ∣ (x+tick*(k+2))*(y+d*(k+2))) := by
  simp only [(by decide : Nat.Prime 13).dvd_mul]
  simp only [mul_add, mul_one]
  unfold tick
  omega

theorem triple (s : W) (k : ℕ) (hh : 0 < (step s).z) :
    charge s k + charge s (k+1) + charge s (k+2) + 2*s.h ≤ 2*(step s).h := by
  cases he : scan (Nat.mul s.n s.z) <;>
    simp only [charge,he,step,Nat.add_eq] at hh ⊢ <;> try omega
  have h1 : ¬ s.z ≤ 1 := by
    intro hs
    rw [← Nat.ble_eq] at hs
    rw [hs] at hh
    contradiction
  have hd : ¬13 ∣ bias s := by
    unfold bias
    rw [if_neg h1]
    split <;> decide
  have := no_three s.n s.z (bias s) hd k
  split_ifs <;> omega

end Wheel369

end

/- Compatibility of translation with a full step. -/
section

namespace Wheel369

set_option maxHeartbeats 750000 in
theorem step_lift (s : W) (k j : ℕ) (hv : Valid (step s)) :
    step (lift k j s) = lift k (j + charge s k) (step s) := by
  have hl := hv.1
  have hr := hv.2
  unfold Room at hr
  cases he : scan (Nat.mul s.n s.z)
  · have hb : bias (step s) = slow := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (h_shift s.a s.e k) hl
    rw [show Nat.add s.a 2 + slow * k =
      Nat.add (s.a+slow*k) 2 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hb : bias (step s) = fast := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (g_shift s.b s.c s.d k) hl
    rw [show Nat.add s.b 3 + fast * k =
      Nat.add (s.b+fast*k) 3 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hb : bias (step s) = fast := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (g_shift s.b s.c s.d k) hl
    rw [show Nat.add s.c 5 + fast * k =
      Nat.add (s.c+fast*k) 5 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hb : bias (step s) = fast := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (g_shift s.b s.c s.d k) hl
    rw [show Nat.add s.d 7 + fast * k =
      Nat.add (s.d+fast*k) 7 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hb : bias (step s) = slow := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (h_shift s.a s.e k) hl
    rw [show Nat.add s.e 11 + slow * k =
      Nat.add (s.e+slow*k) 11 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hz : ¬s.z ≤ 1 := by
      intro h
      rw [← Nat.ble_eq] at h
      simp only [step,he,h] at hl
      contradiction
    have hz' : Nat.ble s.z 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq];exact hz
    have hy : Nat.ble (s.z + bias s*k) 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq];omega
    have hb : bias (step s) = 0 := by simp only [step,he,hz',bias];simp
    conv_lhs => unfold step
    simp only [scan_shift,he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,hz',hy]
    simp only [Nat.mul_eq,Nat.add_eq,zero_mul,add_zero]
    cases hd : dv ((s.n+tick*k)*(s.z+bias s*k)) 13
    · have hdiv : ¬13 ∣ (s.n+tick*k)*(s.z+bias s*k) := by rw [← dv_iff,hd];simp
      rw [if_neg hdiv];congr 1 <;> omega
    · rw [if_pos (dv_iff.mp hd)];congr 1 <;> omega

theorem valid_lift (s : W) (k j : ℕ) (hv : Valid s)
    (hj : 175*(j+64) ≤ s.n+tick*k) : Valid (lift k j s) := by
  obtain ⟨hl,hr⟩ := hv
  unfold Valid Room at *
  simp only [lift, tick, slow, fast] at *
  omega

end Wheel369

end

/- Three-period bound on the count of gates of size at least 17. -/
section

namespace Wheel369

def fees (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => fees k i + charge (run second i) k

def countAt (T : ℕ) : ℕ → ℕ
  | 0 => 2332
  | k+1 => countAt T k + fees k T

theorem run_step (s : W) (i : ℕ) : run s (i+1) = step (run s i) := by
  rw [run_add]
  rfl

variable {T : ℕ}

theorem lap (h : Path second third) (ht : T = tick) : run second T = third := by
  rw [show T = third.n - second.n from ht];exact h.2.1

theorem around (h : Path second third) {i : ℕ} (hi : i ≤ tick) :
    Valid (run second i) := h.2.2 i hi

theorem fee_le (k i : ℕ) : fees k i + second.h ≤ (run second i).h := by
  induction i with
  | zero => simp [fees,run]
  | succ i ih =>
    have := one_charge (run second i) k
    rw [fees, run_step]
    omega

theorem fee_sum (h : Path second third) (k : ℕ) {i : ℕ} (hi : i ≤ tick) :
    fees k i + fees (k+1) i + fees (k+2) i + 2 * second.h ≤ 2 * (run second i).h := by
  induction i with
  | zero => simp [fees,run]
  | succ i ih =>
    have h0 := (around h hi).1
    rw [run_step] at h0
    have := triple (run second i) k h0
    have := ih (by omega)
    rw [fees, fees, fees, run_step]
    omega

theorem fee_bound (h : Path second third) (ht : T = tick) (k : ℕ) : fees k T ≤ 7326 := by
  have e := fee_le k T
  rw [lap h ht] at e
  change _ + 15786 ≤ 23112 at e
  omega

theorem fee_triple (h : Path second third) (ht : T = tick) (k : ℕ) :
    countAt T (k+3) ≤ countAt T k + 14652 := by
  have e := fee_sum h k (le_of_eq ht)
  rw [lap h ht] at e
  change _ + 2 * 15786 ≤ 2 * 23112 at e
  rw [countAt, countAt, countAt]
  omega

theorem count_bound (h : Path second third) (ht : T = tick) (k : ℕ) :
    175*(countAt T (k+1) + 64) ≤ second.n + tick * k := by
  change _ ≤ 2217600 + 1018710 * k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [countAt, countAt]
      have := fee_bound h ht 0
      omega
    | 1 =>
      rw [countAt, countAt, countAt]
      have := fee_bound h ht 0
      have := fee_bound h ht 1
      omega
    | 2 =>
      have e := fee_triple h ht 0
      rw [countAt] at e
      change countAt T (2+1) ≤ 2332 + 14652 at e
      omega
    | k+3 =>
      have := fee_triple h ht (k+1)
      rw [show k + 3 + 1 = k+1+3 by omega]
      have := ih k (by omega)
      omega

theorem fee_mono (k : ℕ) : Monotone (fees k) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [fees]
  omega

theorem period_run (h : Path second third) (_ht : T = tick) (k : ℕ) {i : ℕ} (hi : i ≤ tick) :
    run (lift k (countAt T k) second) i =
      lift k (countAt T k + fees k i) (run second i) := by
  induction i with
  | zero => simp [fees, run]
  | succ i ih =>
    have hw := around h hi
    rw [run_step] at hw
    rw [run_step, ih (by omega), step_lift _ _ _ hw, run_step, fees, add_assoc]

theorem period_valid (h : Path second third) (ht : T = tick) (k : ℕ) {i : ℕ} (hi : i ≤ tick) :
    Valid (run (lift k (countAt T k) second) i) := by
  rw [period_run h ht k hi]
  refine valid_lift _ _ _ (around h hi) ?_
  have hc := count_bound h ht k
  rw [countAt] at hc
  rw [run_n]
  have := fee_mono k (show i ≤ T by omega)
  omega

theorem lift_step_end (k j : ℕ) : lift k j third = lift (k+1) j second := by
  have he : bias second = fast := by decide
  have ht : bias third = fast := by decide
  simp only [lift,he,ht]
  simp only [second,third,tick,slow,fast]
  congr 1 <;> omega

theorem cycle_start (h : Path second third) (ht : T = tick) (k : ℕ) :
    run second (T*k) = lift k (countAt T k) second := by
  induction k with
  | zero => simp [run,lift,second,countAt]
  | succ k ih =>
    rw [mul_add, mul_one, run_add, ih, period_run h ht _ (le_of_eq ht), lap h ht, lift_step_end,
      countAt]

theorem valid_forever (h0 : Path first second) (h : Path second third) (i : ℕ) :
    Valid (run first i) := by
  by_cases hi : i ≤ second.n - first.n
  · exact h0.2.2 _ hi
  let j := i - (second.n - first.n)
  have hj : i = second.n - first.n + (tick*(j/tick) + j%tick) := by
    rw [Nat.div_add_mod]
    dsimp [j]
    omega
  rw [hj, run_add, h0.2.1, run_add, cycle_start h rfl]
  exact period_valid h rfl _ (Nat.mod_lt _ (by decide : 0 < tick)).le

end Wheel369

end

/- Passage from the initial segment to the five-frontier invariant. -/
section

open Finset Original369 OMA.S_oeis_a369272

namespace Wheel369

def mark5 (s : W) (x : ℕ) : Bool :=
  cut x 2 s.a || cut x 3 s.b || cut x 5 s.c || cut x 7 s.d || cut x 11 s.e

structure State (s : W) : Prop where
  hn : 50001 ≤ s.n
  prev : Pattern s.n s.z
  divs : 2 ∣ s.a ∧ 3 ∣ s.b ∧ 5 ∣ s.c ∧ 7 ∣ s.d ∧ 11 ∣ s.e
  used : ∀ x, 1 < x → Small x → (mark5 s x = true ↔ x ∈ past s.n)
  h13 : s.h = #(fires 13 s.n)
  h17 : s.j = #(fires 17 s.n)
  bound : ∀ i, 1 ≤ i → i < s.n → 2*a i ≤ 3*s.n

theorem extend_bound {n : ℕ} (h : ∀ i, 1 ≤ i → i < n → 2*a i ≤ 3*n)
    (ha : 2*a n ≤ 3*(n+1)) : ∀ i, 1 ≤ i → i < n+1 → 2*a i ≤ 3*(n+1) := by
  intro i h1 h2
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ h2) with rfl|hi
  · exact ha
  have := h i h1 hi
  omega

theorem first_state : State first := by
  have hl : 0 < (Start.moves Start.init 49999).z := by rw [Start.checked]; decide
  have hs := Start.moves_ok Start.init_ok 49999 hl
  rw [Start.checked] at hs
  refine ⟨by decide,.inl hs.prev,by decide,?_,hs.h13,hs.h17,?_⟩
  · intro x hx sm
    change _ ↔ x ∈ past Start.last.n
    rw [← hs.used x hx]
    simp only [Start.last,Start.mark,first,mark5,Bool.or_eq_true,cut_iff]
    unfold Small at sm
    omega
  · intro i hi hi'
    have ha : a i ∈ past Start.last.n := (past_mem hs.start).2 ⟨i,hi,hi',rfl⟩
    by_cases h : 1 < a i
    · have hm := (hs.used _ h).2 ha
      simp only [Start.last,Start.mark,Bool.or_eq_true,cut_iff] at hm
      change 2*a i ≤ 3*50001
      omega
    change 2*a i ≤ 3*50001
    omega

theorem filled {s : W} (v : Valid s) {x : ℕ} (sm : Small x) (hx : 8*x ≤ 9*s.n) :
    mark5 s x = true := by
  have hr := v.2
  unfold Room at hr
  simp only [mark5,Bool.or_eq_true,cut_iff]
  unfold Small at sm
  omega

end Wheel369

end

/- Preservation at small gates. -/
section

open Finset Original369 OMA.S_oeis_a369272
namespace Wheel369

set_option maxHeartbeats 1000000 in
theorem gate2 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f2) (pg : pr s.n = 2) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (htest s.a s.e) 2 (s.a+2) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.a + 2 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d2 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inl hx)]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inl hx)]
      simp only [mark5,htest,Bool.or_eq_true,cut_iff,dv_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,y,s.b,s.c,s.d,s.e,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨hd,d3,d5,d7,d11⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

set_option maxHeartbeats 1000000 in
theorem gate3 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f3) (pg : pr s.n = 3) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (gtest s.b s.c s.d) 3 (s.b+3) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.b + 3 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d3 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inr (.inl hx))]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inr (.inl hx))]
      simp only [mark5,gtest,Bool.or_eq_true,cut_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,s.a,y,s.c,s.d,s.e,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨d2,hd,d5,d7,d11⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

set_option maxHeartbeats 1000000 in
theorem gate5 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f5) (pg : pr s.n = 5) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (gtest s.b s.c s.d) 5 (s.c+5) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.c + 5 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d5 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inl hx)))]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inl hx)))]
      simp only [mark5,gtest,Bool.or_eq_true,cut_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,s.a,s.b,y,s.d,s.e,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨d2,d3,hd,d7,d11⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

set_option maxHeartbeats 1000000 in
theorem gate7 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f7) (pg : pr s.n = 7) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (gtest s.b s.c s.d) 7 (s.d+7) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.d + 7 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d7 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inr (.inl hx))))]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inr (.inl hx))))]
      simp only [mark5,gtest,Bool.or_eq_true,cut_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,s.a,s.b,s.c,y,s.e,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨d2,d3,d5,hd,d11⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

set_option maxHeartbeats 1000000 in
theorem gate11 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f11) (pg : pr s.n = 11) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (htest s.a s.e) 11 (s.e+11) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.e + 11 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d11 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inr (.inr hx))))]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inr (.inr hx))))]
      simp only [mark5,htest,Bool.or_eq_true,cut_iff,dv_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,s.a,s.b,s.c,s.d,y,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨d2,d3,d5,d7,hd⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

end Wheel369

end

/- Preservation at large gates. -/
section

open Finset Original369 OMA.S_oeis_a369272

namespace Wheel369

theorem debit {s : W} (hn : 2 ≤ s.n) (pg : 13 ≤ pr s.n) (hz : s.z = a (s.n-1)) :
    dv (Nat.mul s.n s.z) 13 = true ↔ 17 ≤ pr s.n := by
  rw [dv_iff, Nat.mul_eq, hz]
  constructor
  · intro hd
    by_contra! h
    obtain ⟨hpp, hnd⟩ := prime_info hn
    have he : pr s.n = 13 :=
      (by decide : ∀ r < 17, Nat.Prime r → 13 ≤ r → r = 13) _ h hpp pg
    rw [he] at hnd
    contradiction
  · intro h
    exact smaller (by decide) (by omega)

theorem big_step {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .big) (pg : 13 ≤ pr s.n) : State (step s) := by
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hr := v.2
  unfold Room at hr
  have ha := high_small h.hn pg h.bound (by rw [← h.h13]; omega) (by rw [← h.h17]; omega)
  have hbig : ¬ Small (a s.n) := by
    intro sm
    have hpos : 1 < a s.n :=
      (prime_info hn).1.two_le.trans (Nat.le_of_dvd (positive _ (by omega)) (next_spec hn).2)
    exact (next_spec hn).1 ((h.used _ hpos sm).1 (filled v sm ha))
  have hz : Nat.ble s.z 1 = false := by
    cases e : Nat.ble s.z 1
    · rfl
    have := u.1
    simp only [step,he,e] at this
    contradiction
  have hprev : s.z = a (s.n-1) := h.prev.resolve_right fun heq ↦ by
    rw [heq.1] at hz
    contradiction
  have hj := debit hn pg hprev
  simp only [step,he,hz,Nat.add_eq]
  refine ⟨Nat.le_succ_of_le h.hn,.inr ⟨rfl,hbig⟩,h.divs,?_,?_,?_,?_⟩
  · intro x hpos sm
    have hne : x ≠ a s.n := by rintro rfl; contradiction
    change mark5 s x = true ↔ x ∈ past (s.n+1)
    rw [past_step hn,mem_insert, h.used _ hpos sm,or_iff_right hne]
  · simp only [fire_step 13 hn, if_pos pg, ← h.h13]
  · simp only [fire_step 17 hn, ← hj, ← h.h17]
    cases dv (Nat.mul s.n s.z) 13 <;> rfl
  · exact extend_bound h.bound (by omega)

end Wheel369

end

/- The invariant holds forever and identifies the term at each period boundary. -/
section

open Finset Original369 OMA.S_oeis_a369272
namespace Wheel369

theorem real_step {s : W} (h : State s) (v : Valid s) (u : Valid (step s)) :
    State (step s) := by
  have pg := scan_spec (le_trans (by decide) h.hn) h.prev
  cases he : scan (Nat.mul s.n s.z) <;> rw [he] at pg <;> dsimp only at pg
  · exact gate2 h v u he pg
  · exact gate3 h v u he pg
  · exact gate5 h v u he pg
  · exact gate7 h v u he pg
  · exact gate11 h v u he pg
  · exact big_step h v u he pg

theorem states (h0 : Path first second) (h : Path second third) (i : ℕ) :
    State (run first i) := by
  induction i with
  | zero => exact first_state
  | succ i ih =>
    rw [run_step]
    apply real_step ih (valid_forever h0 h i)
    rw [← run_step]
    exact valid_forever h0 h _

theorem advance {s t : W} (h : Path s t) (hs : ∀ i, State (run s i)) (j : ℕ) :
    State (run t j) := by
  have r := hs (t.n - s.n + j)
  rw [run_add,h.2.1] at r
  exact r

theorem aligned (h0 : Path first second) (h : Path second third) (k : ℕ) :
    a (2217600 + tick*k - 1) = 2834655 + fast*k := by
  have ht := advance h0 (states h0 h) (tick*k)
  rw [cycle_start h rfl] at ht
  have hp := ht.prev
  have hb : bias second = fast := by decide
  simp only [lift,hb] at hp
  change Pattern (2217600 + tick*k) (2834655 + fast*k) at hp
  exact (hp.resolve_right (by rintro ⟨e,_⟩;omega)).symm

theorem small_seen (h0 : Path first second) (h : Path second third) {m : ℕ} (hm : 1 < m)
    (sm : Small m) : ∃ i, 1 ≤ i ∧ a i = m := by
  have st := states h0 h m
  have hv := valid_forever h0 h m
  have hn : (run first m).n = 50001 + m := run_n first m
  have mem := (st.used m hm sm).1 (filled hv sm (by omega))
  obtain ⟨i,hi,_,he⟩ := (past_mem (by omega)).1 mem
  exact ⟨i,hi,he⟩

end Wheel369

end

/- Arithmetic progressions furnishing each large gate. -/
section

open Original369 Finset
namespace Wheel369

theorem beyond {p : ℕ} (hp : p.Prime) (hp' : 13 ≤ p) : ¬p ∣ 2310 := by
  rw [show 2310 = 2*3*5*7*11 by decide]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

theorem good_offset {p : ℕ} (hp : p.Prime) (hp' : 13 ≤ p) :
    ∃ i : ℕ, ¬p ∣ (2217600 + tick*i) * (2834655 + fast*i) := by
  by_contra! h
  apply beyond hp hp'
  have hd := Nat.dvd_gcd (h 0) (h 1)
  exact hp.dvd_of_dvd_pow (dvd_trans hd (by decide : _ ∣ 2310^3))

theorem crt_late {R M : ℕ} (hr : 0 < R) (hm : 0 < M) (co : M.Coprime R)
    (c K : ℕ) : ∃ j, K ≤ c + M*j ∧ R ∣ c + M*j := by
  obtain ⟨b,hc,hb⟩ := Nat.chineseRemainder co c 0
  let w := M * R * (K+c)
  have hw : K+c ≤ w := Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hr)
  have hd : M ∣ w := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd' : R ∣ w := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : c ≡ b+w [MOD M] := by
    simpa only [add_zero] using hc.symm.add (Nat.modEq_zero_iff_dvd.mpr hd).symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega)).1 he
  have eq : c + M*j = b+w := by omega
  refine ⟨j,by omega,?_⟩
  rw [eq]
  exact dvd_add (Nat.modEq_zero_iff_dvd.mp hb) hd'

theorem schedule {p : ℕ} (hp : p.Prime) (hp' : 13 ≤ p) (K : ℕ) :
    ∃ k, K ≤ 2217600 + tick*k ∧ ¬p ∣ (2217600 + tick*k) * (2834655 + fast*k) ∧
      ∀ r : ℕ, r.Prime → r < p → r ∣ 2217600 + tick*k := by
  let S := (smalls p).filter (fun r ↦ 13 ≤ r)
  have hS (r) (hr : r ∈ S) : r < p ∧ r.Prime ∧ 13 ≤ r := by
    rw [show S = _ from rfl, mem_filter, mem_smalls] at hr
    exact ⟨hr.1.1,hr.1.2,hr.2⟩
  have hR : 0 < piP S := piP_pos fun r hr ↦ (hS r hr).2.1
  have hc : (tick*p).Coprime (piP S) := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hrp,hpr,hr'⟩ := hS r hr
    refine Nat.Coprime.mul_left (Nat.Coprime.symm (hpr.coprime_iff_not_dvd.2 ?_))
      ((Nat.coprime_primes hp hpr).2 (by omega))
    intro hd
    exact beyond hpr hr' (hpr.dvd_of_dvd_pow (dvd_trans hd (by decide : tick ∣ 2310^3)))
  obtain ⟨i,hi⟩ := good_offset hp hp'
  obtain ⟨j,hk,hj⟩ := crt_late hR (Nat.mul_pos (by decide) hp.pos) hc (2217600+tick*i) K
  let k := i+p*j
  have hn : 2217600+tick*k = 2217600+tick*i+tick*p*j := by unfold k; ring
  rw [← hn] at hk hj
  refine ⟨k,hk,?_,?_⟩
  · have hki : k ≡ i [MOD p] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p j)).add_left i
    have eq := ((hki.mul_left tick).add_left 2217600).mul ((hki.mul_left fast).add_left 2834655)
    exact fun hd ↦ hi ((eq.dvd_iff (dvd_refl p)).1 hd)
  · intro r hr hrp
    by_cases ht : 13 ≤ r
    · exact dvd_trans (show r ∣ piP S from dvd_prod_of_mem (fun x ↦ x)
        (mem_filter.mpr ⟨mem_smalls.mpr ⟨hrp,hr⟩,ht⟩)) hj
    have e : r ∣ 2217600 ∧ r ∣ tick :=
      (by decide : ∀ r < 13, Nat.Prime r → r ∣ 2217600 ∧ r ∣ tick) r (by omega) hr
    exact dvd_add e.1 (dvd_mul_of_dvd_left e.2 k)

end Wheel369

end

/- Surjectivity and bijectivity. -/
section

open Original369 OMA.S_oeis_a369272
namespace Wheel369

theorem occurs (h0 : Path first second) (h : Path second third) {p : ℕ}
    (hp : p.Prime) (hp' : 13 ≤ p) (K : ℕ) :
    ∃ n, 2 ≤ n ∧ K ≤ n ∧ pr n = p := by
  obtain ⟨k,hk,hd,hf⟩ := schedule hp hp' K
  let n := 2217600 + tick*k
  have hn : 2 ≤ n := by unfold n;omega
  have hnd : ¬p ∣ n*a (n-1) := by unfold n;rw [aligned h0 h]; exact hd
  refine ⟨n,hn,hk,le_antisymm (pr_le hp hnd) ?_⟩
  by_contra! hlt
  exact (prime_info hn).2 (dvd_mul_of_dvd_left (hf _ (prime_info hn).1 hlt) _)

theorem large_seen (h0 : Path first second) (h : Path second third) {m : ℕ}
    (hm : 1 < m) (hs : ¬ Small m) : ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm)
  have hp' : 13 ≤ p := by
    by_contra! hh
    have e : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 :=
      (by decide : ∀ r < 13, Nat.Prime r → r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11) p hh hp
    rcases e with rfl|rfl|rfl|rfl|rfl <;> unfold Small at hs <;> tauto
  let f : ℕ → ℕ := fun i ↦ a (i+1)
  have inj : Function.Injective f := by
    intro i j e
    exact Nat.succ.inj (Original369.injective (i:=i+1) (j:=j+1) (by omega) (by omega) e)
  obtain ⟨K,hK⟩ := ((Set.finite_Iic m).preimage (f:=f) inj.injOn).bddAbove
  obtain ⟨n,hn,hkn,he⟩ := occurs h0 h hp hp' (K+2)
  have hm' : m ∈ past n := by
    by_contra hmem
    have hl := least hn (by omega : 0 < m) hmem (he.symm ▸ hd)
    have hb : n - 1 ≤ K := hK (show f (n-1) ≤ m by
      unfold f
      rwa [Nat.sub_add_cancel (by omega)])
    omega
  obtain ⟨i,hi,_,e⟩ := (past_mem hn).1 hm'
  exact ⟨i,hi,e⟩

theorem complete (h0 : Path first second) (h : Path second third) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun i hi ↦ positive i hi,fun _ hi _ hj he ↦ Original369.injective hi hj he,?_⟩
  intro m hm
  change 1 ≤ m at hm
  change ∃ i, 1 ≤ i ∧ a i = m
  rcases eq_or_lt_of_le hm with rfl|hm
  · exact ⟨1,le_rfl,rfl⟩
  by_cases sm : Small m
  · exact small_seen h0 h hm sm
  · exact large_seen h0 h hm sm

end Wheel369

end

/- Kernel certificates covering the transient and one complete period. -/
section

namespace Wheel369

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1 : Path first
    ⟨52801,63302,67452,67475,67438,63283,67438,393,63⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg2 : Path ⟨52801,63302,67452,67475,67438,63283,67438,393,63⟩
    ⟨55601,66656,71016,71115,71022,66539,71016,409,68⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg3 : Path ⟨55601,66656,71016,71115,71022,66539,71016,409,68⟩
    ⟨58401,69988,74646,74660,74641,69971,74641,424,70⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg4 : Path ⟨58401,69988,74646,74660,74641,69971,74641,424,70⟩
    ⟨61201,73406,78204,78215,78197,73414,78197,441,73⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg5 : Path ⟨61201,73406,78204,78215,78197,73414,78197,441,73⟩
    ⟨64001,76784,81759,81805,81746,76747,81759,461,75⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg6 : Path ⟨64001,76784,81759,81805,81746,76747,81759,461,75⟩
    ⟨66801,80144,85338,85365,85344,80168,80168,482,76⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg7 : Path ⟨66801,80144,85338,85365,85344,80168,80168,482,76⟩
    ⟨69601,83456,88938,88950,88956,83501,88956,503,78⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg8 : Path ⟨69601,83456,88938,88950,88956,83501,88956,503,78⟩
    ⟨72401,86854,92502,92520,92512,86834,92502,523,81⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg9 : Path ⟨72401,86854,92502,92520,92512,86834,92502,523,81⟩
    ⟨75201,90158,96087,96120,96096,90178,1,548,84⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg10 : Path ⟨75201,90158,96087,96120,96096,90178,1,548,84⟩
    ⟨78001,93482,99693,99725,99701,93467,99701,565,87⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg11 : Path ⟨78001,93482,99693,99725,99701,93467,99701,565,87⟩
    ⟨80801,96898,103266,103265,103264,96811,103266,581,90⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg12 : Path ⟨80801,96898,103266,103265,103264,96811,103266,581,90⟩
    ⟨83601,100276,106812,106870,106813,100243,106813,599,91⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg13 : Path ⟨83601,100276,106812,106870,106813,100243,106813,599,91⟩
    ⟨86401,103654,110382,110400,110383,103609,110383,628,97⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg14 : Path ⟨86401,103654,110382,110400,110383,103609,110383,628,97⟩
    ⟨89201,106978,113976,113995,113967,106997,113976,648,99⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg15 : Path ⟨89201,106978,113976,113995,113967,106997,113976,648,99⟩
    ⟨92001,110254,117579,117600,117551,110297,117579,675,105⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg16 : Path ⟨92001,110254,117579,117600,117551,110297,117579,675,105⟩
    ⟨94801,113606,121131,121210,121142,113597,121142,699,107⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg17 : Path ⟨94801,113606,121131,121210,121142,113597,121142,699,107⟩
    ⟨97601,116918,124743,124765,124747,116864,124743,725,107⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg18 : Path ⟨97601,116918,124743,124765,124747,116864,124743,725,107⟩
    ⟨100401,120266,128301,128400,128296,120241,128296,744,111⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg19 : Path ⟨100401,120266,128301,128400,128296,120241,128296,744,111⟩
    ⟨103201,123548,131904,132035,131908,123563,131908,760,114⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg20 : Path ⟨103201,123548,131904,132035,131908,123563,131908,760,114⟩
    ⟨106001,126884,135528,135630,135541,126764,135541,770,116⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg21 : Path ⟨106001,126884,135528,135630,135541,126764,135541,770,116⟩
    ⟨108801,130268,139128,139130,139139,130229,139139,789,119⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg22 : Path ⟨108801,130268,139128,139130,139139,130229,139139,789,119⟩
    ⟨111601,133666,142653,142750,142646,133661,142646,810,120⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg23 : Path ⟨111601,133666,142653,142750,142646,133661,142646,810,120⟩
    ⟨114401,136994,146247,146315,146258,136873,146247,836,125⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg24 : Path ⟨114401,136994,146247,146315,146258,136873,146247,836,125⟩
    ⟨117201,140306,149871,149880,149863,140261,149871,855,128⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg25 : Path ⟨117201,140306,149871,149880,149863,140261,149871,855,128⟩
    ⟨120001,143692,153399,153490,153398,143671,153398,878,130⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg26 : Path ⟨120001,143692,153399,153490,153398,143671,153398,878,130⟩
    ⟨122801,147052,156987,157065,156968,147037,156987,897,136⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg27 : Path ⟨122801,147052,156987,157065,156968,147037,156987,897,136⟩
    ⟨125601,150434,160563,160565,160552,150403,160563,927,137⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg28 : Path ⟨125601,150434,160563,160565,160552,150403,160563,927,137⟩
    ⟨128401,153862,164118,164125,164108,153659,164108,944,140⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg29 : Path ⟨128401,153862,164118,164125,164108,153659,164108,944,140⟩
    ⟨131201,157268,167679,167680,167671,157223,167679,960,143⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg30 : Path ⟨131201,157268,167679,167680,167671,157223,167679,960,143⟩
    ⟨134001,160642,171237,171255,171248,160523,171237,984,146⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg31 : Path ⟨134001,160642,171237,171255,171248,160523,171237,984,146⟩
    ⟨136801,163978,174819,174865,174811,163999,174811,999,149⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg32 : Path ⟨136801,163978,174819,174865,174811,163999,174811,999,149⟩
    ⟨139601,167396,178389,178405,178395,167431,178389,1016,151⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg33 : Path ⟨139601,167396,178389,178405,178395,167431,178389,1016,151⟩
    ⟨142401,170816,181941,181940,181937,170797,181941,1039,154⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg34 : Path ⟨142401,170816,181941,181940,181937,170797,181941,1039,154⟩
    ⟨145201,174212,185472,185525,185458,174163,185458,1065,159⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg35 : Path ⟨145201,174212,185472,185525,185458,174163,185458,1065,159⟩
    ⟨148001,177526,189048,189150,189028,177419,189028,1090,163⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg36 : Path ⟨148001,177526,189048,189150,189028,177419,189028,1090,163⟩
    ⟨150801,180902,192612,192680,192598,180917,180917,1116,167⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg37 : Path ⟨150801,180902,192612,192680,192598,180917,180917,1116,167⟩
    ⟨153601,184264,196173,196290,196147,184327,196147,1134,170⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg38 : Path ⟨153601,184264,196173,196290,196147,184327,196147,1134,170⟩
    ⟨156401,187696,199764,199770,199766,187682,199764,1152,172⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg39 : Path ⟨156401,187696,199764,199770,199766,187682,199764,1152,172⟩
    ⟨159201,191074,203331,203370,203343,190949,203331,1168,173⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg40 : Path ⟨159201,191074,203331,203370,203343,190949,203331,1168,173⟩
    ⟨162001,194354,206946,206970,206962,194381,206962,1188,175⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg41 : Path ⟨162001,194354,206946,206970,206962,194381,206962,1188,175⟩
    ⟨164801,197696,210513,210625,210511,197549,210513,1206,178⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg42 : Path ⟨164801,197696,210513,210625,210511,197549,210513,1206,178⟩
    ⟨167601,201074,214089,214175,214102,201058,214102,1225,178⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg43 : Path ⟨167601,201074,214089,214175,214102,201058,214102,1225,178⟩
    ⟨170401,204356,217683,217795,217714,204391,217714,1246,180⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg44 : Path ⟨170401,204356,217683,217795,217714,204391,217714,1246,180⟩
    ⟨173201,207686,221331,221350,221312,207691,221331,1260,185⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg45 : Path ⟨173201,207686,221331,221350,221312,207691,221331,1260,185⟩
    ⟨176001,211024,224913,224940,224931,210947,1,1278,186⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg46 : Path ⟨176001,211024,224913,224940,224931,210947,1,1278,186⟩
    ⟨178801,214334,228501,228550,228494,214324,228494,1303,191⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg47 : Path ⟨178801,214334,228501,228550,228494,214324,228494,1303,191⟩
    ⟨181601,217628,232104,232165,232099,217591,232104,1323,194⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg48 : Path ⟨181601,217628,232104,232165,232099,217591,232104,1323,194⟩
    ⟨184401,220958,235689,235760,235662,220957,235689,1347,197⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg49 : Path ⟨184401,220958,235689,235760,235662,220957,235689,1347,197⟩
    ⟨187201,224324,239268,239315,239281,224279,239281,1366,202⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg50 : Path ⟨187201,224324,239268,239315,239281,224279,239281,1366,202⟩
    ⟨190001,227648,242868,242930,242872,227557,242868,1381,203⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg51 : Path ⟨190001,227648,242868,242930,242872,227557,242868,1381,203⟩
    ⟨192801,230948,246444,246580,246442,230989,246442,1398,205⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg52 : Path ⟨192801,230948,246444,246580,246442,230989,246442,1398,205⟩
    ⟨195601,234376,249987,250160,249991,234223,249991,1418,207⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg53 : Path ⟨195601,234376,249987,250160,249991,234223,249991,1418,207⟩
    ⟨198401,237632,253629,253780,253603,237589,253629,1434,208⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg54 : Path ⟨198401,237632,253629,253780,253603,237589,253629,1434,208⟩
    ⟨201201,240956,257274,257290,257278,240911,257278,1450,212⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg55 : Path ⟨201201,240956,257274,257290,257278,240911,257278,1450,212⟩
    ⟨204001,244382,260823,260845,260827,244376,260827,1469,218⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg56 : Path ⟨204001,244382,260823,260845,260827,244376,260827,1469,218⟩
    ⟨206801,247796,264357,264405,264348,247808,264357,1494,220⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg57 : Path ⟨206801,247796,264357,264405,264348,247808,264357,1494,220⟩
    ⟨209601,251078,267951,268045,267981,250987,267981,1514,225⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg58 : Path ⟨209601,251078,267951,268045,267981,250987,267981,1514,225⟩
    ⟨212401,254416,271572,271625,271579,254419,271579,1524,227⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg59 : Path ⟨212401,254416,271572,271625,271579,254419,271579,1524,227⟩
    ⟨215201,257812,275154,275175,275149,257774,275154,1542,233⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg60 : Path ⟨215201,257812,275154,275175,275149,257774,275154,1542,233⟩
    ⟨218001,261182,278721,278730,278719,261173,278721,1566,240⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg61 : Path ⟨218001,261182,278721,278730,278719,261173,278721,1566,240⟩
    ⟨220801,264562,282282,282285,282289,264539,282289,1590,243⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg62 : Path ⟨220801,264562,282282,282285,282289,264539,282289,1590,243⟩
    ⟨223601,267902,285867,285905,285859,267916,285867,1604,244⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg63 : Path ⟨223601,267902,285867,285905,285859,267916,285867,1604,244⟩
    ⟨226401,271252,289449,289490,289429,271249,289449,1626,247⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg64 : Path ⟨226401,271252,289449,289490,289429,271249,289449,1626,247⟩
    ⟨229201,274606,293022,293105,293006,274637,293006,1640,248⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg65 : Path ⟨229201,274606,293022,293105,293006,274637,293006,1640,248⟩
    ⟨232001,278006,296613,296615,296597,277937,296613,1662,253⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg66 : Path ⟨232001,278006,296613,296615,296597,277937,296613,1662,253⟩
    ⟨234801,281312,300192,300240,300181,281336,300192,1683,257⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg67 : Path ⟨234801,281312,300192,300240,300181,281336,300192,1683,257⟩
    ⟨237601,284708,303768,303775,303758,284647,303758,1704,260⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg68 : Path ⟨237601,284708,303768,303775,303758,284647,303758,1704,260⟩
    ⟨240401,288094,307311,307365,307307,288046,307311,1728,263⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg69 : Path ⟨240401,288094,307311,307365,307307,288046,307311,1728,263⟩
    ⟨243201,291422,310902,310980,310891,291412,310902,1742,267⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg70 : Path ⟨243201,291422,310902,310980,310891,291412,310902,1742,267⟩
    ⟨246001,294716,314514,314600,314503,294712,314503,1759,270⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg71 : Path ⟨246001,294716,314514,314600,314503,294712,314503,1759,270⟩
    ⟨248801,298054,318129,318145,318122,298001,318129,1779,272⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg72 : Path ⟨248801,298054,318129,318145,318122,298001,318129,1779,272⟩
    ⟨251601,301466,321669,321695,321671,301433,321671,1804,275⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg73 : Path ⟨251601,301466,321669,321695,321671,301433,321671,1804,275⟩
    ⟨254401,304834,325233,325265,325234,304777,325234,1828,279⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg74 : Path ⟨254401,304834,325233,325265,325234,304777,325234,1828,279⟩
    ⟨257201,308146,328839,328855,328832,308099,328839,1848,281⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg75 : Path ⟨257201,308146,328839,328855,328832,308099,328839,1848,281⟩
    ⟨260001,311534,332412,332430,332402,311509,332412,1864,284⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg76 : Path ⟨260001,311534,332412,332430,332402,311509,332412,1864,284⟩
    ⟨262801,314906,335973,336010,335986,314897,335986,1884,285⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg77 : Path ⟨262801,314906,335973,336010,335986,314897,335986,1884,285⟩
    ⟨265601,318278,339561,339565,339563,318307,339561,1901,288⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg78 : Path ⟨265601,318278,339561,339565,339563,318307,339561,1901,288⟩
    ⟨268401,321646,343104,343170,343126,321728,343104,1921,292⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg79 : Path ⟨268401,321646,343104,343170,343126,321728,343104,1921,292⟩
    ⟨271201,324992,346674,346815,346654,324973,324973,1942,293⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg80 : Path ⟨271201,324992,346674,346815,346654,324973,324973,1942,293⟩
    ⟨274001,328364,350256,350405,350259,328339,350256,1953,296⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg81 : Path ⟨274001,328364,350256,350405,350259,328339,350256,1953,296⟩
    ⟨276801,331726,353862,353940,353843,331727,353862,1972,300⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg82 : Path ⟨276801,331726,353862,353940,353843,331727,353862,1972,300⟩
    ⟨279601,334972,357498,357545,357511,334939,357511,1994,302⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg83 : Path ⟨279601,334972,357498,357545,357511,334939,357511,1994,302⟩
    ⟨282401,338314,361059,361175,361074,338294,361059,2013,309⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg84 : Path ⟨282401,338314,361059,361175,361074,338294,361059,2013,309⟩
    ⟨285201,341702,364668,364670,364679,341627,364679,2034,311⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg85 : Path ⟨285201,341702,364668,364670,364679,341627,364679,2034,311⟩
    ⟨288001,345052,368229,368245,368242,345092,368242,2059,312⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg86 : Path ⟨288001,345052,368229,368245,368242,345092,368242,2059,312⟩
    ⟨290801,348476,371751,371825,371749,348469,371751,2085,317⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg87 : Path ⟨290801,348476,371751,371825,371749,348469,371751,2085,317⟩
    ⟨293601,351742,375327,375515,375319,351791,375327,2104,322⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg88 : Path ⟨293601,351742,375327,375515,375319,351791,375327,2104,322⟩
    ⟨296401,355106,378927,379070,378938,355091,378938,2121,323⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg89 : Path ⟨296401,355106,378927,379070,378938,355091,378938,2121,323⟩
    ⟨299201,358402,382584,382615,382578,358369,382584,2138,328⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg90 : Path ⟨299201,358402,382584,382615,382578,358369,382584,2138,328⟩
    ⟨302001,361762,386157,386210,386141,361768,386157,2155,331⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg91 : Path ⟨302001,361762,386157,386210,386141,361768,386157,2155,331⟩
    ⟨304801,365186,389691,389800,389683,365167,389683,2173,336⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg92 : Path ⟨304801,365186,389691,389800,389683,365167,389683,2173,336⟩
    ⟨307601,368548,393303,393335,393309,368489,393303,2188,340⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg93 : Path ⟨307601,368548,393303,393335,393309,368489,393303,2188,340⟩
    ⟨310401,371972,396864,396865,396851,371954,396864,2209,341⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg94 : Path ⟨310401,371972,396864,396865,396851,371954,396864,2209,341⟩
    ⟨313201,375344,400374,400470,400386,375386,375386,2238,346⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg95 : Path ⟨313201,375344,400374,400470,400386,375386,375386,2238,346⟩
    ⟨316001,378682,404001,404015,403998,378697,404001,2257,349⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg96 : Path ⟨316001,378682,404001,404015,403998,378697,404001,2257,349⟩
    ⟨318801,382028,407574,407605,407561,381953,407574,2281,351⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg97 : Path ⟨318801,382028,407574,407605,407561,381953,407574,2281,351⟩
    ⟨321601,385418,411147,411155,411159,385363,411159,2299,352⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg98 : Path ⟨321601,385418,411147,411155,411159,385363,411159,2299,352⟩
    ⟨324401,388858,414684,414715,414687,388817,414684,2316,353⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg99 : Path ⟨324401,388858,414684,414715,414687,388817,414684,2316,353⟩
    ⟨327201,392194,418284,418325,418264,392183,418284,2331,355⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg100 : Path ⟨327201,392194,418284,418325,418264,392183,418284,2331,355⟩
    ⟨330001,395492,421896,421940,421897,395417,421897,2347,358⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg101 : Path ⟨330001,395492,421896,421940,421897,395417,421897,2347,358⟩
    ⟨332801,398912,425448,425455,425439,398893,425448,2374,360⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg102 : Path ⟨332801,398912,425448,425455,425439,398893,425448,2374,360⟩
    ⟨335601,402214,429054,429070,429058,402193,429058,2388,361⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg103 : Path ⟨335601,402214,429054,429070,429058,402193,429058,2388,361⟩
    ⟨338401,405568,432636,432680,432628,405548,432628,2404,363⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg104 : Path ⟨338401,405568,432636,432680,432628,405548,432628,2404,363⟩
    ⟨341201,408914,436227,436265,436226,408848,436227,2422,366⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg105 : Path ⟨341201,408914,436227,436265,436226,408848,436227,2422,366⟩
    ⟨344001,412264,439821,439820,439817,412247,439821,2443,368⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg106 : Path ⟨344001,412264,439821,439820,439817,412247,439821,2443,368⟩
    ⟨346801,415598,443346,443490,443366,415547,443366,2465,369⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg107 : Path ⟨346801,415598,443346,443490,443366,415547,443366,2465,369⟩
    ⟨349601,418888,446988,447060,446992,418913,446992,2482,373⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg108 : Path ⟨349601,418888,446988,447060,446992,418913,446992,2482,373⟩
    ⟨352401,422312,450564,450590,450569,422279,450569,2498,375⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg109 : Path ⟨352401,422312,450564,450590,450569,422279,450569,2498,375⟩
    ⟨355201,425564,454164,454245,454153,425557,454153,2522,379⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg110 : Path ⟨355201,425564,454164,454245,454153,425557,454153,2522,379⟩
    ⟨358001,428992,457698,457800,457688,428989,428989,2546,382⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg111 : Path ⟨358001,428992,457698,457800,457688,428989,428989,2546,382⟩
    ⟨360801,432412,461259,461345,461272,432388,461272,2562,386⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg112 : Path ⟨360801,432412,461259,461345,461272,432388,461272,2562,386⟩
    ⟨363601,435776,464862,464870,464863,435787,435787,2583,388⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg113 : Path ⟨363601,435776,464862,464870,464863,435787,435787,2583,388⟩
    ⟨366401,439148,468432,468450,468433,439076,468433,2604,392⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg114 : Path ⟨366401,439148,468432,468450,468433,439076,468433,2604,392⟩
    ⟨369201,442432,472044,472075,472031,442387,472044,2621,396⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg115 : Path ⟨369201,442432,472044,472075,472031,442387,472044,2621,396⟩
    ⟨372001,445822,475611,475620,475629,445687,475629,2644,400⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg116 : Path ⟨372001,445822,475611,475620,475629,445687,475629,2644,400⟩
    ⟨374801,449128,479196,479245,479164,449119,479196,2666,401⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg117 : Path ⟨374801,449128,479196,479245,479164,449119,479196,2666,401⟩
    ⟨377601,452512,482751,482825,482741,452507,482751,2686,407⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg118 : Path ⟨377601,452512,482751,482825,482741,452507,482751,2686,407⟩
    ⟨380401,455906,486288,486390,486311,455873,486311,2711,411⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg119 : Path ⟨380401,455906,486288,486390,486311,455873,486311,2711,411⟩
    ⟨383201,459332,489882,489895,489881,459239,489882,2728,412⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg120 : Path ⟨383201,459332,489882,489895,489881,459239,489882,2728,412⟩
    ⟨386001,462718,493422,493505,493409,462671,493422,2746,415⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg121 : Path ⟨386001,462718,493422,493505,493409,462671,493422,2746,415⟩
    ⟨388801,466084,497013,497075,497014,466103,497014,2761,418⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg122 : Path ⟨388801,466084,497013,497075,497014,466103,497014,2761,418⟩
    ⟨391601,469516,500586,500615,500577,469436,500586,2775,421⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg123 : Path ⟨391601,469516,500586,500615,500577,469436,500586,2775,421⟩
    ⟨394401,472876,504162,504200,504154,472868,504154,2793,421⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg124 : Path ⟨394401,472876,504162,504200,504154,472868,504154,2793,421⟩
    ⟨397201,476206,507744,507780,507731,476201,476201,2817,422⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg125 : Path ⟨397201,476206,507744,507780,507731,476201,476201,2817,422⟩
    ⟨400001,479548,511329,511395,511294,479567,511329,2835,426⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg126 : Path ⟨400001,479548,511329,511395,511294,479567,511329,2835,426⟩
    ⟨402801,482936,514866,514985,514843,482933,514866,2858,429⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg127 : Path ⟨402801,482936,514866,514985,514843,482933,514866,2858,429⟩
    ⟨405601,486232,518463,518595,518476,486244,518476,2877,430⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg128 : Path ⟨405601,486232,518463,518595,518476,486244,518476,2877,430⟩
    ⟨408401,489586,522093,522090,522088,489533,522093,2900,434⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg129 : Path ⟨408401,489586,522093,522090,522088,489533,522093,2900,434⟩
    ⟨411201,492946,525654,525700,525658,492899,525658,2918,439⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg130 : Path ⟨411201,492946,525654,525700,525658,492899,525658,2918,439⟩
    ⟨414001,496366,529203,529275,529193,496364,529193,2935,444⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg131 : Path ⟨414001,496366,529203,529275,529193,496364,529193,2935,444⟩
    ⟨416801,499784,532776,532775,532763,499774,532776,2957,449⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg132 : Path ⟨416801,499784,532776,532775,532763,499774,532776,2957,449⟩
    ⟨419601,503126,536331,536375,536326,503107,536331,2986,453⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg133 : Path ⟨419601,503126,536331,536375,536326,503107,536331,2986,453⟩
    ⟨422401,506512,539898,539935,539861,506473,539861,3009,457⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg134 : Path ⟨422401,506512,539898,539935,539861,506473,539861,3009,457⟩
    ⟨425201,509798,543516,543565,543494,509707,543516,3023,462⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg135 : Path ⟨425201,509798,543516,543565,543494,509707,543516,3023,462⟩
    ⟨428001,513154,547077,547150,547092,513139,547077,3043,465⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg136 : Path ⟨428001,513154,547077,547150,547092,513139,547077,3043,465⟩
    ⟨430801,516506,550638,550740,550662,516527,550662,3068,468⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg137 : Path ⟨430801,516506,550638,550740,550662,516527,550662,3068,468⟩
    ⟨433601,519866,554259,554285,554267,519871,554259,3083,470⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg138 : Path ⟨433601,519866,554259,554285,554267,519871,554259,3083,470⟩
    ⟨436401,523228,557841,557850,557837,523193,557841,3104,476⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg139 : Path ⟨436401,523228,557841,557850,557837,523193,557841,3104,476⟩
    ⟨439201,526664,561384,561390,561379,526537,561379,3125,480⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg140 : Path ⟨439201,526664,561384,561390,561379,526537,561379,3125,480⟩
    ⟨442001,530132,564891,564945,564886,530123,564891,3145,482⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg141 : Path ⟨442001,530132,564891,564945,564886,530123,564891,3145,482⟩
    ⟨444801,533536,568437,568510,568449,533401,568449,3168,484⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg142 : Path ⟨444801,533536,568437,568510,568449,533401,568449,3168,484⟩
    ⟨447601,536876,572022,572085,572026,536866,572026,3191,488⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg143 : Path ⟨447601,536876,572022,572085,572026,536866,572026,3191,488⟩
    ⟨450401,540292,575589,575615,575582,540298,575589,3209,490⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg144 : Path ⟨450401,540292,575589,575615,575582,540298,575589,3209,490⟩
    ⟨453201,543638,579144,579210,579166,543686,579144,3231,492⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg145 : Path ⟨453201,543638,579144,579210,579166,543686,579144,3231,492⟩
    ⟨456001,547018,582741,582790,582722,546887,582722,3249,497⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg146 : Path ⟨456001,547018,582741,582790,582722,546887,582722,3249,497⟩
    ⟨458801,550384,586314,586365,586306,550418,586314,3265,499⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg147 : Path ⟨458801,550384,586314,586365,586306,550418,586314,3265,499⟩
    ⟨461601,553772,589857,589930,589869,553751,589869,3292,505⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg148 : Path ⟨461601,553772,589857,589930,589869,553751,589869,3292,505⟩
    ⟨464401,557134,593451,593500,593432,557117,593432,3310,509⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg149 : Path ⟨464401,557134,593451,593500,593432,557117,593432,3310,509⟩
    ⟨467201,560486,597042,597075,597044,560494,597042,3326,511⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg150 : Path ⟨467201,560486,597042,597075,597044,560494,597042,3326,511⟩
    ⟨470001,563914,600588,600620,600593,563827,600593,3349,513⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg151 : Path ⟨470001,563914,600588,600620,600593,563827,600593,3349,513⟩
    ⟨472801,567214,604164,604265,604156,567149,604156,3370,517⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg152 : Path ⟨472801,567214,604164,604265,604156,567149,604156,3370,517⟩
    ⟨475601,570544,607797,607805,607796,570449,607797,3385,521⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg153 : Path ⟨475601,570544,607797,607805,607796,570449,607797,3385,521⟩
    ⟨478401,573904,611376,611385,611366,573859,611376,3405,526⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg154 : Path ⟨478401,573904,611376,611385,611366,573859,611376,3405,526⟩
    ⟨481201,577298,614907,614990,614908,577313,614908,3424,527⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg155 : Path ⟨481201,577298,614907,614990,614908,577313,614908,3424,527⟩
    ⟨484001,580654,618504,618510,618506,580547,618504,3453,529⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg156 : Path ⟨484001,580654,618504,618510,618506,580547,618504,3453,529⟩
    ⟨486801,583988,622092,622110,622097,583913,622092,3472,530⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg157 : Path ⟨486801,583988,622092,622110,622097,583913,622092,3472,530⟩
    ⟨489601,587372,625638,625675,625604,587257,625604,3502,535⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg158 : Path ⟨489601,587372,625638,625675,625604,587257,625604,3502,535⟩
    ⟨492401,590728,629196,629275,629202,590711,629196,3521,538⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg159 : Path ⟨492401,590728,629196,629275,629202,590711,629196,3521,538⟩
    ⟨495201,594068,632787,632850,632793,594077,632793,3540,541⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg160 : Path ⟨495201,594068,632787,632850,632793,594077,632793,3540,541⟩
    ⟨498001,597458,636357,636405,636356,597388,636356,3563,547⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg161 : Path ⟨498001,597458,636357,636405,636356,597388,636356,3563,547⟩
    ⟨500801,600842,639927,639935,639933,600743,639927,3590,550⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg162 : Path ⟨500801,600842,639927,639935,639933,600743,639927,3590,550⟩
    ⟨503601,604294,643449,643480,643433,604252,643433,3613,555⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg163 : Path ⟨503601,604294,643449,643480,643433,604252,643433,3613,555⟩
    ⟨506401,607772,646962,646995,646954,607739,646954,3638,559⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg164 : Path ⟨506401,607772,646962,646995,646954,607739,646954,3638,559⟩
    ⟨509201,611162,650532,650545,650524,611039,650532,3660,559⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg165 : Path ⟨509201,611162,650532,650545,650524,611039,650532,3660,559⟩
    ⟨512001,614476,654114,654170,654129,614482,654129,3675,562⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg166 : Path ⟨512001,614476,654114,654170,654129,614482,654129,3675,562⟩
    ⟨514801,617822,657729,657730,657734,617804,657734,3692,563⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg167 : Path ⟨514801,617822,657729,657730,657734,617804,657734,3692,563⟩
    ⟨517601,621164,661299,661310,661283,621137,661299,3720,565⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg168 : Path ⟨517601,621164,661299,661310,661283,621137,661299,3720,565⟩
    ⟨520401,624514,664836,664930,664839,624503,664839,3745,568⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg169 : Path ⟨520401,624514,664836,664930,664839,624503,664839,3745,568⟩
    ⟨523201,627898,668424,668475,668423,627847,668423,3765,572⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg170 : Path ⟨523201,627898,668424,668475,668423,627847,668423,3765,572⟩
    ⟨526001,631294,671991,672035,671993,631268,671991,3783,574⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg171 : Path ⟨526001,631294,671991,672035,671993,631268,671991,3783,574⟩
    ⟨528801,634652,675573,675600,675591,634733,634733,3800,577⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg172 : Path ⟨528801,634652,675573,675600,675591,634733,634733,3800,577⟩
    ⟨531601,638002,679158,679185,679147,638033,679147,3822,582⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg173 : Path ⟨531601,638002,679158,679185,679147,638033,679147,3822,582⟩
    ⟨534401,641378,682737,682755,682717,641344,682737,3842,585⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg174 : Path ⟨534401,641378,682737,682755,682717,641344,682737,3842,585⟩
    ⟨537201,644702,686301,686375,686294,644677,1,3865,591⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg175 : Path ⟨537201,644702,686301,686375,686294,644677,1,3865,591⟩
    ⟨540001,648044,689898,689965,689864,647999,689864,3882,594⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg176 : Path ⟨540001,648044,689898,689965,689864,647999,689864,3882,594⟩
    ⟨542801,651422,693447,693565,693476,651442,693447,3895,597⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg177 : Path ⟨542801,651422,693447,693565,693476,651442,693447,3895,597⟩
    ⟨545601,654728,697089,697145,697102,654643,697102,3911,599⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg178 : Path ⟨545601,654728,697089,697145,697102,654643,697102,3911,599⟩
    ⟨548401,658066,700689,700735,700707,657998,700707,3927,602⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg179 : Path ⟨548401,658066,700689,700735,700707,657998,700707,3927,602⟩
    ⟨551201,661382,704304,704305,704298,661309,704304,3948,606⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg180 : Path ⟨551201,661382,704304,704305,704298,661309,704304,3948,606⟩
    ⟨554001,664736,707886,707905,707861,664774,707886,3963,609⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg181 : Path ⟨554001,664736,707886,707905,707861,664774,707886,3963,609⟩
    ⟨556801,668068,711483,711480,711487,668096,711487,3981,611⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg182 : Path ⟨556801,668068,711483,711480,711487,668096,711487,3981,611⟩
    ⟨559601,671372,715083,715105,715071,671374,715083,4001,615⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg183 : Path ⟨559601,671372,715083,715105,715071,671374,715083,4001,615⟩
    ⟨562401,674692,718671,718710,718669,674641,718671,4023,618⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg184 : Path ⟨562401,674692,718671,718710,718669,674641,718671,4023,618⟩
    ⟨565201,678086,722238,722250,722246,678007,722246,4045,621⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg185 : Path ⟨565201,678086,722238,722250,722246,678007,722246,4045,621⟩
    ⟨568001,681524,725778,725785,725774,681593,725778,4064,622⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg186 : Path ⟨568001,681524,725778,725785,725774,681593,725778,4064,622⟩
    ⟨570801,684856,729348,729400,729344,684904,729344,4086,624⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg187 : Path ⟨570801,684856,729348,729400,729344,684904,729344,4086,624⟩
    ⟨573601,688234,732939,732955,732928,688171,732928,4105,625⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg188 : Path ⟨573601,688234,732939,732955,732928,688171,732928,4105,625⟩
    ⟨576401,691606,736518,736515,736512,691636,736518,4123,626⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg189 : Path ⟨576401,691606,736518,736515,736512,691636,736518,4123,626⟩
    ⟨579201,695038,740049,740070,740033,694991,740033,4147,632⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg190 : Path ⟨579201,695038,740049,740070,740033,694991,740033,4147,632⟩
    ⟨582001,698408,743622,743620,743617,698401,743617,4170,634⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg191 : Path ⟨582001,698408,743622,743620,743617,698401,743617,4170,634⟩
    ⟨584801,701782,747174,747210,747187,701866,747187,4189,639⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg192 : Path ⟨584801,701782,747174,747210,747187,701866,747187,4189,639⟩
    ⟨587601,705182,750738,750770,750743,705067,750743,4213,641⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg193 : Path ⟨587601,705182,750738,750770,750743,705067,750743,4213,641⟩
    ⟨590401,708556,754311,754360,754292,708499,754292,4231,642⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg194 : Path ⟨590401,708556,754311,754360,754292,708499,754292,4231,642⟩
    ⟨593201,711908,757899,757930,757897,711887,757899,4247,643⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg195 : Path ⟨593201,711908,757899,757930,757897,711887,757899,4247,643⟩
    ⟨596001,715324,761451,761465,761453,715297,761453,4272,646⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg196 : Path ⟨596001,715324,761451,761465,761453,715297,761453,4272,646⟩
    ⟨598801,718666,765024,765060,765044,718663,765044,4291,649⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg197 : Path ⟨598801,718666,765024,765060,765044,718663,765044,4291,649⟩
    ⟨601601,722002,768603,768665,768607,722051,768603,4312,652⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg198 : Path ⟨601601,722002,768603,768665,768607,722051,768603,4312,652⟩
    ⟨604401,725332,772221,772240,772212,725351,772221,4329,654⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg199 : Path ⟨604401,725332,772221,772240,772212,725351,772221,4329,654⟩
    ⟨607201,728764,775749,775820,775726,728783,775726,4348,657⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg200 : Path ⟨607201,728764,775749,775820,775726,728783,775726,4348,657⟩
    ⟨610001,732206,779313,779295,779310,732127,779313,4372,661⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg201 : Path ⟨610001,732206,779313,779295,779310,732127,779313,4372,661⟩
    ⟨612801,735568,782868,782900,782873,735449,782873,4394,664⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg202 : Path ⟨612801,735568,782868,782900,782873,735449,782873,4394,664⟩
    ⟨615601,738926,786453,786460,786422,738958,786422,4416,666⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg203 : Path ⟨615601,738926,786453,786460,786422,738958,786422,4416,666⟩
    ⟨618401,742342,790011,790025,790006,742324,790011,4431,667⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg204 : Path ⟨618401,742342,790011,790025,790006,742324,790011,4431,667⟩
    ⟨621201,745642,793608,793660,793604,745646,793604,4447,670⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg205 : Path ⟨621201,745642,793608,793660,793604,745646,793604,4447,670⟩
    ⟨624001,748988,797181,797230,797174,748957,797174,4473,675⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg206 : Path ⟨624001,748988,797181,797230,797174,748957,797174,4473,675⟩
    ⟨626801,752398,800742,800790,800758,752356,800742,4488,677⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg207 : Path ⟨626801,752398,800742,800790,800758,752356,800742,4488,677⟩
    ⟨629601,755744,804342,804370,804328,755711,1,4506,679⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg208 : Path ⟨629601,755744,804342,804370,804328,755711,1,4506,679⟩
    ⟨632401,759128,807891,807950,807877,759187,807877,4527,682⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg209 : Path ⟨632401,759128,807891,807950,807877,759187,807877,4527,682⟩
    ⟨635201,762508,811452,811555,811461,762509,811452,4542,683⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg210 : Path ⟨635201,762508,811452,811555,811461,762509,811452,4542,683⟩
    ⟨638001,765862,815076,815080,815087,765809,815087,4561,684⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg211 : Path ⟨638001,765862,815076,815080,815087,765809,815087,4561,684⟩
    ⟨640801,769288,818631,818650,818594,769252,818594,4577,685⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg212 : Path ⟨640801,769288,818631,818650,818594,769252,818594,4577,685⟩
    ⟨643601,772514,822228,822350,822227,772508,822228,4597,690⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg213 : Path ⟨643601,772514,822228,822350,822227,772508,822228,4597,690⟩
    ⟨646401,775892,825807,825900,825797,775907,825807,4616,694⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg214 : Path ⟨646401,775892,825807,825900,825797,775907,825807,4616,694⟩
    ⟨649201,779278,829347,829495,829353,779207,829353,4638,697⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg215 : Path ⟨649201,779278,829347,829495,829353,779207,829353,4638,697⟩
    ⟨652001,782596,832971,833080,832979,782617,832971,4650,697⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg216 : Path ⟨652001,782596,832971,833080,832979,782617,832971,4650,697⟩
    ⟨654801,785948,836574,836615,836584,785873,836574,4673,701⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg217 : Path ⟨654801,785948,836574,836615,836584,785873,836574,4673,701⟩
    ⟨657601,789398,840111,840150,840119,789437,840119,4692,703⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg218 : Path ⟨657601,789398,840111,840150,840119,789437,840119,4692,703⟩
    ⟨660401,792832,843669,843700,843661,792803,843669,4709,705⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg219 : Path ⟨660401,792832,843669,843700,843661,792803,843669,4709,705⟩
    ⟨663201,796168,847248,847300,847259,796037,847259,4732,709⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg220 : Path ⟨663201,796168,847248,847300,847259,796037,847259,4732,709⟩
    ⟨666001,799588,850812,850830,850801,799601,850801,4749,709⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg221 : Path ⟨666001,799588,850812,850830,850801,799601,850801,4749,709⟩
    ⟨668801,802898,854397,854480,854371,802934,854397,4764,714⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg222 : Path ⟨668801,802898,854397,854480,854371,802934,854397,4764,714⟩
    ⟨671601,806248,857976,858085,857969,806234,857976,4782,720⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg223 : Path ⟨671601,806248,857976,858085,857969,806234,857976,4782,720⟩
    ⟨674401,809636,861546,861620,861553,809633,861553,4804,722⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg224 : Path ⟨674401,809636,861546,861620,861553,809633,861553,4804,722⟩
    ⟨677201,812978,865164,865195,865158,812977,865164,4816,722⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg225 : Path ⟨677201,812978,865164,865195,865158,812977,865164,4816,722⟩
    ⟨680001,816446,868692,868700,868679,816409,868679,4841,723⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg226 : Path ⟨680001,816446,868692,868700,868679,816409,868679,4841,723⟩
    ⟨682801,819772,872283,872280,872291,819808,872291,4862,729⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg227 : Path ⟨682801,819772,872283,872280,872291,819808,872291,4862,729⟩
    ⟨685601,823108,875862,875895,875854,823097,875862,4883,734⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg228 : Path ⟨685601,823108,875862,875895,875854,823097,875862,4883,734⟩
    ⟨688401,826498,879429,879430,879431,826496,879431,4907,740⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg229 : Path ⟨688401,826498,879429,879430,879431,826496,879431,4907,740⟩
    ⟨691201,829936,882972,882980,882973,829807,829807,4926,744⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg230 : Path ⟨691201,829936,882972,882980,882973,829807,829807,4926,744⟩
    ⟨694001,833306,886554,886595,886557,833162,886554,4937,745⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg231 : Path ⟨694001,833306,886554,886595,886557,833162,886554,4937,745⟩
    ⟨696801,836648,890139,890160,890141,836539,890141,4959,747⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg232 : Path ⟨696801,836648,890139,890160,890141,836539,890141,4959,747⟩
    ⟨699601,840034,893691,893725,893718,840004,893718,4981,749⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg233 : Path ⟨699601,840034,893691,893725,893718,840004,893718,4981,749⟩
    ⟨702401,843404,897273,897305,897274,843337,897273,5001,751⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg234 : Path ⟨702401,843404,897273,897305,897274,843337,897273,5001,751⟩
    ⟨705201,846766,900861,900890,900851,846758,900851,5014,753⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg235 : Path ⟨705201,846766,900861,900890,900851,846758,900851,5014,753⟩
    ⟨708001,850142,904422,904470,904449,850091,904449,5032,755⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg236 : Path ⟨708001,850142,904422,904470,904449,850091,904449,5032,755⟩
    ⟨710801,853604,907971,907970,907963,853567,907971,5055,759⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg237 : Path ⟨710801,853604,907971,907970,907963,853567,907971,5055,759⟩
    ⟨713601,856964,911544,911545,911533,856889,911544,5077,762⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg238 : Path ⟨713601,856964,911544,911545,911533,856889,911544,5077,762⟩
    ⟨716401,860308,915099,915170,915103,860299,915103,5097,765⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg239 : Path ⟨716401,860308,915099,915170,915103,860299,915103,5097,765⟩
    ⟨719201,863656,918702,918755,918708,863621,918702,5110,768⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg240 : Path ⟨719201,863656,918702,918755,918708,863621,918702,5110,768⟩
    ⟨722001,867022,922284,922335,922271,867031,922284,5128,770⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg241 : Path ⟨722001,867022,922284,922335,922271,867031,922284,5128,770⟩
    ⟨724801,870392,925851,925930,925834,870353,925834,5148,773⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg242 : Path ⟨724801,870392,925851,925930,925834,870353,925834,5148,773⟩
    ⟨727601,873716,929469,929470,929446,873697,929469,5171,775⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg243 : Path ⟨727601,873716,929469,929470,929446,873697,929469,5171,775⟩
    ⟨730401,877096,933006,933095,932981,877063,933006,5190,776⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg244 : Path ⟨730401,877096,933006,933095,932981,877063,933006,5190,776⟩
    ⟨733201,880454,936564,936690,936572,880429,936572,5212,782⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg245 : Path ⟨733201,880454,936564,936690,936572,880429,936572,5212,782⟩
    ⟨736001,883804,940134,940315,940114,883817,940134,5229,786⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg246 : Path ⟨736001,883804,940134,940315,940114,883817,940134,5229,786⟩
    ⟨738801,887156,943746,943840,943754,887183,943754,5248,790⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg247 : Path ⟨738801,887156,943746,943840,943754,887183,943754,5248,790⟩
    ⟨741601,890476,947367,947390,947366,890516,947366,5266,793⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg248 : Path ⟨741601,890476,947367,947390,947366,890516,947366,5266,793⟩
    ⟨744401,893864,950931,950975,950929,893827,950931,5286,796⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg249 : Path ⟨744401,893864,950931,950975,950929,893827,950931,5286,796⟩
    ⟨747201,897178,954537,954580,954548,897182,954548,5300,797⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg250 : Path ⟨747201,897178,954537,954580,954548,897182,954548,5300,797⟩
    ⟨750001,900556,958119,958135,958132,900493,958132,5320,800⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg251 : Path ⟨750001,900556,958119,958135,958132,900493,958132,5320,800⟩
    ⟨752801,903956,961677,961685,961688,903881,961677,5343,804⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg252 : Path ⟨752801,903956,961677,961685,961688,903881,961677,5343,804⟩
    ⟨755601,907238,965253,965350,965258,907093,965258,5368,807⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg253 : Path ⟨755601,907238,965253,965350,965258,907093,965258,5368,807⟩
    ⟨758401,910496,968862,968980,968863,910481,968863,5388,809⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg254 : Path ⟨758401,910496,968862,968980,968863,910481,968863,5388,809⟩
    ⟨761201,913928,972456,972455,972454,913847,972456,5408,814⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg255 : Path ⟨761201,913928,972456,972455,972454,913847,972456,5408,814⟩
    ⟨764001,917272,976002,976060,975982,917279,975982,5437,819⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg256 : Path ⟨764001,917272,976002,976060,975982,917279,975982,5437,819⟩
    ⟨766801,920596,979581,979690,979573,920579,979573,5453,820⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg257 : Path ⟨766801,920596,979581,979690,979573,920579,979573,5453,820⟩
    ⟨769601,923962,983196,983205,983192,923989,983196,5471,823⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg258 : Path ⟨769601,923962,983196,983205,983192,923989,983196,5471,823⟩
    ⟨772401,927358,986766,986775,986741,927377,986766,5489,825⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg259 : Path ⟨772401,927358,986766,986775,986741,927377,986766,5489,825⟩
    ⟨775201,930758,990312,990335,990332,930611,990332,5512,827⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg260 : Path ⟨775201,930758,990312,990335,990332,930611,990332,5512,827⟩
    ⟨778001,934058,993921,993945,993916,934021,993921,5530,833⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg261 : Path ⟨778001,934058,993921,993945,993916,934021,993921,5530,833⟩
    ⟨780801,937436,997503,997530,997493,937387,997503,5545,835⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg262 : Path ⟨780801,937436,997503,997530,997493,937387,997503,5545,835⟩
    ⟨783601,940762,1001088,1001115,1001084,940753,1001084,5566,837⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg263 : Path ⟨783601,940762,1001088,1001115,1001084,940753,1001084,5566,837⟩
    ⟨786401,944134,1004652,1004705,1004647,944119,1004652,5586,837⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg264 : Path ⟨786401,944134,1004652,1004705,1004647,944119,1004652,5586,837⟩
    ⟨789201,947528,1008222,1008260,1008224,947441,1008224,5604,838⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg265 : Path ⟨789201,947528,1008222,1008260,1008224,947441,1008224,5604,838⟩
    ⟨792001,950848,1011816,1011880,1011822,950807,1011822,5620,839⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg266 : Path ⟨792001,950848,1011816,1011880,1011822,950807,1011822,5620,839⟩
    ⟨794801,954202,1015407,1015445,1015406,954206,1015407,5639,842⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg267 : Path ⟨794801,954202,1015407,1015445,1015406,954206,1015407,5639,842⟩
    ⟨797601,957538,1018977,1019040,1018983,957539,1018977,5662,845⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg268 : Path ⟨797601,957538,1018977,1019040,1018983,957539,1018977,5662,845⟩
    ⟨800401,960956,1022553,1022585,1022546,960949,1022546,5679,846⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg269 : Path ⟨800401,960956,1022553,1022585,1022546,960949,1022546,5679,846⟩
    ⟨803201,964198,1026174,1026205,1026172,964183,1026174,5703,848⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg270 : Path ⟨803201,964198,1026174,1026205,1026172,964183,1026174,5703,848⟩
    ⟨806001,967586,1029732,1029770,1029728,967604,1029728,5726,851⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg271 : Path ⟨806001,967586,1029732,1029770,1029728,967604,1029728,5726,851⟩
    ⟨808801,970952,1033323,1033330,1033326,971003,1033326,5741,852⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg272 : Path ⟨808801,970952,1033323,1033330,1033326,971003,1033326,5741,852⟩
    ⟨811601,974366,1036881,1036905,1036882,974314,1036881,5759,854⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg273 : Path ⟨811601,974366,1036881,1036905,1036882,974314,1036881,5759,854⟩
    ⟨814401,977716,1040439,1040490,1040473,977647,1040439,5781,857⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg274 : Path ⟨814401,977716,1040439,1040490,1040473,977647,1040439,5781,857⟩
    ⟨817201,981122,1044024,1044045,1044022,981101,1044022,5796,860⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg275 : Path ⟨817201,981122,1044024,1044045,1044022,981101,1044022,5796,860⟩
    ⟨820001,984476,1047588,1047650,1047592,984401,1047588,5818,862⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg276 : Path ⟨820001,984476,1047588,1047650,1047592,984401,1047588,5818,862⟩
    ⟨822801,987796,1051173,1051230,1051183,987778,1051173,5842,867⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg277 : Path ⟨822801,987796,1051173,1051230,1051183,987778,1051173,5842,867⟩
    ⟨825601,991226,1054728,1054740,1054732,991243,1054732,5866,873⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg278 : Path ⟨825601,991226,1054728,1054740,1054732,991243,1054732,5866,873⟩
    ⟨828401,994562,1058289,1058375,1058288,994543,1058289,5887,877⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg279 : Path ⟨828401,994562,1058289,1058375,1058288,994543,1058289,5887,877⟩
    ⟨831201,997952,1061874,1061930,1061872,997909,1061872,5904,879⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg280 : Path ⟨831201,997952,1061874,1061930,1061872,997909,1061872,5904,879⟩
    ⟨834001,1001314,1065471,1065475,1065463,1001297,1065463,5923,882⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg281 : Path ⟨834001,1001314,1065471,1065475,1065463,1001297,1065463,5923,882⟩
    ⟨836801,1004684,1069032,1069050,1069033,1004641,1069033,5946,884⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg282 : Path ⟨836801,1004684,1069032,1069050,1069033,1004641,1069033,5946,884⟩
    ⟨839601,1008116,1072572,1072595,1072568,1008106,1072572,5968,888⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg283 : Path ⟨839601,1008116,1072572,1072595,1072568,1008106,1072572,5968,888⟩
    ⟨842401,1011536,1076121,1076120,1076117,1011527,1076117,5993,890⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg284 : Path ⟨842401,1011536,1076121,1076120,1076117,1011527,1076117,5993,890⟩
    ⟨845201,1014926,1079664,1079695,1079666,1014827,1079664,6019,896⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg285 : Path ⟨845201,1014926,1079664,1079695,1079666,1014827,1079664,6019,896⟩
    ⟨848001,1018394,1083204,1083220,1083208,1018369,1083208,6034,901⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg286 : Path ⟨848001,1018394,1083204,1083220,1083208,1018369,1083208,6034,901⟩
    ⟨850801,1021744,1086762,1086820,1086743,1021768,1021768,6057,905⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg287 : Path ⟨850801,1021744,1086762,1086820,1086743,1021768,1021768,6057,905⟩
    ⟨853601,1025218,1090302,1090325,1090299,1025189,1090302,6079,913⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg288 : Path ⟨853601,1025218,1090302,1090325,1090299,1025189,1090302,6079,913⟩
    ⟨856401,1028536,1093887,1093925,1093876,1028423,1093887,6103,917⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg289 : Path ⟨856401,1028536,1093887,1093925,1093876,1028423,1093887,6103,917⟩
    ⟨859201,1031908,1097463,1097465,1097453,1031899,1097453,6127,921⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg290 : Path ⟨859201,1031908,1097463,1097465,1097453,1031899,1097453,6127,921⟩
    ⟨862001,1035142,1101081,1101125,1101079,1035089,1101081,6149,923⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg291 : Path ⟨862001,1035142,1101081,1101125,1101079,1035089,1101081,6149,923⟩
    ⟨864801,1038466,1104678,1104705,1104677,1038389,1104678,6171,923⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg292 : Path ⟨864801,1038466,1104678,1104705,1104677,1038389,1104678,6171,923⟩
    ⟨867601,1041808,1108227,1108345,1108233,1041766,1108233,6191,927⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg293 : Path ⟨867601,1041808,1108227,1108345,1108233,1041766,1108233,6191,927⟩
    ⟨870401,1045202,1111788,1111890,1111789,1045187,1111788,6217,930⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg294 : Path ⟨870401,1045202,1111788,1111890,1111789,1045187,1111788,6217,930⟩
    ⟨873201,1048528,1115391,1115450,1115359,1048553,1115391,6240,931⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg295 : Path ⟨873201,1048528,1115391,1115450,1115359,1048553,1115391,6240,931⟩
    ⟨876001,1051846,1118979,1119005,1118999,1051864,1118999,6265,935⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg296 : Path ⟨876001,1051846,1118979,1119005,1118999,1051864,1118999,6265,935⟩
    ⟨878801,1055212,1122552,1122585,1122548,1055197,1122552,6290,936⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg297 : Path ⟨878801,1055212,1122552,1122585,1122548,1055197,1122552,6290,936⟩
    ⟨881601,1058678,1126092,1126120,1126104,1058684,1126104,6302,938⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg298 : Path ⟨881601,1058678,1126092,1126120,1126104,1058684,1126104,6302,938⟩
    ⟨884401,1061954,1129698,1129765,1129681,1061929,1,6325,944⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg299 : Path ⟨884401,1061954,1129698,1129765,1129681,1061929,1,6325,944⟩
    ⟨887201,1065298,1133268,1133360,1133272,1065251,1133268,6345,948⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg300 : Path ⟨887201,1065298,1133268,1133360,1133272,1065251,1133268,6345,948⟩
    ⟨890001,1068656,1136886,1136910,1136884,1068617,1136886,6359,952⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg301 : Path ⟨890001,1068656,1136886,1136910,1136884,1068617,1136886,6359,952⟩
    ⟨892801,1071946,1140492,1140525,1140503,1071961,1140503,6377,954⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg302 : Path ⟨892801,1071946,1140492,1140525,1140503,1071961,1140503,6377,954⟩
    ⟨895601,1075292,1144071,1144145,1144073,1075261,1144071,6393,958⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg303 : Path ⟨895601,1075292,1144071,1144145,1144073,1075261,1144071,6393,958⟩
    ⟨898401,1078634,1147662,1147690,1147657,1078748,1147657,6415,963⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg304 : Path ⟨898401,1078634,1147662,1147690,1147657,1078748,1147657,6415,963⟩
    ⟨901201,1081984,1151271,1151290,1151234,1081993,1151234,6428,968⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg305 : Path ⟨901201,1081984,1151271,1151290,1151234,1081993,1151234,6428,968⟩
    ⟨904001,1085446,1154808,1154810,1154797,1085447,1154808,6447,969⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg306 : Path ⟨904001,1085446,1154808,1154810,1154797,1085447,1154808,6447,969⟩
    ⟨906801,1088702,1158387,1158470,1158402,1088714,1158402,6473,973⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg307 : Path ⟨906801,1088702,1158387,1158470,1158402,1088714,1158402,6473,973⟩
    ⟨909601,1091998,1161981,1162100,1161986,1091981,1161986,6495,974⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg308 : Path ⟨909601,1091998,1161981,1162100,1161986,1091981,1161986,6495,974⟩
    ⟨912401,1095386,1165548,1165650,1165528,1095391,1165528,6519,979⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg309 : Path ⟨912401,1095386,1165548,1165650,1165528,1095391,1165528,6519,979⟩
    ⟨915201,1098704,1169178,1169210,1169168,1098757,1169178,6532,980⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg310 : Path ⟨915201,1098704,1169178,1169210,1169168,1098757,1169178,6532,980⟩
    ⟨918001,1102084,1172748,1172780,1172766,1102057,1102057,6551,982⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg311 : Path ⟨918001,1102084,1172748,1172780,1172766,1102057,1102057,6551,982⟩
    ⟨920801,1105442,1176342,1176345,1176336,1105379,1176342,6571,986⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg312 : Path ⟨920801,1105442,1176342,1176345,1176336,1105379,1176342,6571,986⟩
    ⟨923601,1108784,1179909,1179970,1179927,1108778,1179927,6588,987⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg313 : Path ⟨923601,1108784,1179909,1179970,1179927,1108778,1179927,6588,987⟩
    ⟨926401,1112114,1183482,1183600,1183469,1112023,1183469,6609,990⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg314 : Path ⟨926401,1112114,1183482,1183600,1183469,1112023,1183469,6609,990⟩
    ⟨929201,1115396,1187094,1187190,1187102,1115389,1187094,6633,991⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg315 : Path ⟨929201,1115396,1187094,1187190,1187102,1115389,1187094,6633,991⟩
    ⟨932001,1118762,1190664,1190775,1190644,1118777,1190664,6653,995⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg316 : Path ⟨932001,1118762,1190664,1190775,1190644,1118777,1190664,6653,995⟩
    ⟨934801,1122098,1194288,1194330,1194284,1121923,1194284,6671,996⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg317 : Path ⟨934801,1122098,1194288,1194330,1194284,1121923,1194284,6671,996⟩
    ⟨937601,1125454,1197876,1197885,1197854,1125377,1197876,6692,1000⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg318 : Path ⟨937601,1125454,1197876,1197885,1197854,1125377,1197876,6692,1000⟩
    ⟨940401,1128842,1201437,1201450,1201438,1128809,1201438,6710,1002⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg319 : Path ⟨940401,1128842,1201437,1201450,1201438,1128809,1201438,6710,1002⟩
    ⟨943201,1132172,1205016,1205045,1205036,1132153,1205036,6732,1005⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg320 : Path ⟨943201,1132172,1205016,1205045,1205036,1132153,1205036,6732,1005⟩
    ⟨946001,1135496,1208607,1208635,1208578,1135508,1208607,6757,1008⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg321 : Path ⟨946001,1135496,1208607,1208635,1208578,1135508,1208607,6757,1008⟩
    ⟨948801,1138922,1212153,1212170,1212127,1138951,1212127,6781,1014⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg322 : Path ⟨948801,1138922,1212153,1212170,1212127,1138951,1212127,6781,1014⟩
    ⟨951601,1142236,1215729,1215770,1215746,1142207,1215746,6805,1020⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg323 : Path ⟨951601,1142236,1215729,1215770,1215746,1142207,1215746,6805,1020⟩
    ⟨954401,1145542,1219326,1219410,1219337,1145518,1219337,6822,1024⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg324 : Path ⟨954401,1145542,1219326,1219410,1219337,1145518,1219337,6822,1024⟩
    ⟨957201,1148912,1222932,1222950,1222921,1148807,1222932,6839,1027⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg325 : Path ⟨957201,1148912,1222932,1222950,1222921,1148807,1222932,6839,1027⟩
    ⟨960001,1152254,1226508,1226540,1226498,1152283,1152283,6858,1033⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg326 : Path ⟨960001,1152254,1226508,1226540,1226498,1152283,1152283,6858,1033⟩
    ⟨962801,1155638,1230078,1230115,1230068,1155583,1230078,6877,1036⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg327 : Path ⟨962801,1155638,1230078,1230115,1230068,1155583,1230078,6877,1036⟩
    ⟨965601,1158986,1233642,1233725,1233631,1158971,1233642,6899,1040⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg328 : Path ⟨965601,1158986,1233642,1233725,1233631,1158971,1233642,6899,1040⟩
    ⟨968401,1162286,1237224,1237320,1237236,1162304,1162304,6924,1044⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg329 : Path ⟨968401,1162286,1237224,1237320,1237236,1162304,1162304,6924,1044⟩
    ⟨971201,1165622,1240851,1240860,1240862,1165571,1240851,6945,1048⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg330 : Path ⟨971201,1165622,1240851,1240860,1240862,1165571,1240851,6945,1048⟩
    ⟨974001,1168946,1244451,1244465,1244453,1168871,1244453,6961,1050⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg331 : Path ⟨974001,1168946,1244451,1244465,1244453,1168871,1244453,6961,1050⟩
    ⟨976801,1172254,1248033,1248070,1248023,1172303,1248023,6986,1055⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg332 : Path ⟨976801,1172254,1248033,1248070,1248023,1172303,1248023,6986,1055⟩
    ⟨979601,1175648,1251618,1251620,1251607,1175471,1251618,7005,1058⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg333 : Path ⟨979601,1175648,1251618,1251620,1251607,1175471,1251618,7005,1058⟩
    ⟨982401,1179022,1255173,1255200,1255191,1179013,1179013,7022,1063⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg334 : Path ⟨982401,1179022,1255173,1255200,1255191,1179013,1179013,7022,1063⟩
    ⟨985201,1182476,1258704,1258715,1258691,1182401,1258691,7051,1064⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg335 : Path ⟨985201,1182476,1258704,1258715,1258691,1182401,1258691,7051,1064⟩
    ⟨988001,1185806,1262298,1262305,1262289,1185701,1262298,7072,1067⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg336 : Path ⟨988001,1185806,1262298,1262305,1262289,1185701,1262298,7072,1067⟩
    ⟨990801,1189106,1265871,1265945,1265873,1189133,1265871,7093,1069⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg337 : Path ⟨990801,1189106,1265871,1265945,1265873,1189133,1265871,7093,1069⟩
    ⟨993601,1192454,1269468,1269510,1269464,1192411,1269464,7113,1071⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg338 : Path ⟨993601,1192454,1269468,1269510,1269464,1192411,1269464,7113,1071⟩
    ⟨996401,1195784,1273029,1273155,1273041,1195766,1273029,7132,1077⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg339 : Path ⟨996401,1195784,1273029,1273155,1273041,1195766,1273029,7132,1077⟩
    ⟨999201,1199144,1276602,1276760,1276583,1199132,1276583,7150,1079⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg340 : Path ⟨999201,1199144,1276602,1276760,1276583,1199132,1276583,7150,1079⟩
    ⟨1002001,1202528,1280214,1280235,1280209,1202531,1280209,7171,1082⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg341 : Path ⟨1002001,1202528,1280214,1280235,1280209,1202531,1280209,7171,1082⟩
    ⟨1004801,1205912,1283787,1283795,1283786,1205809,1283787,7191,1083⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg342 : Path ⟨1004801,1205912,1283787,1283795,1283786,1205809,1283787,7191,1083⟩
    ⟨1007601,1209238,1287369,1287405,1287377,1209274,1287377,7209,1084⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg343 : Path ⟨1007601,1209238,1287369,1287405,1287377,1209274,1287377,7209,1084⟩
    ⟨1010401,1212518,1290972,1291040,1290961,1212541,1290961,7230,1085⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg344 : Path ⟨1010401,1212518,1290972,1291040,1290961,1212541,1290961,7230,1085⟩
    ⟨1013201,1215794,1294593,1294625,1294587,1215731,1294593,7257,1088⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg345 : Path ⟨1013201,1215794,1294593,1294625,1294587,1215731,1294593,7257,1088⟩
    ⟨1016001,1219142,1298166,1298200,1298164,1219097,1298164,7281,1092⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg346 : Path ⟨1016001,1219142,1298166,1298200,1298164,1219097,1298164,7281,1092⟩
    ⟨1018801,1222406,1301781,1301830,1301762,1222331,1301762,7304,1097⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg347 : Path ⟨1018801,1222406,1301781,1301830,1301762,1222331,1301762,7304,1097⟩
    ⟨1021601,1225802,1305348,1305390,1305374,1225796,1305374,7319,1099⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg348 : Path ⟨1021601,1225802,1305348,1305390,1305374,1225796,1305374,7319,1099⟩
    ⟨1024401,1229114,1308924,1309030,1308916,1229107,1308916,7340,1103⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg349 : Path ⟨1024401,1229114,1308924,1309030,1308916,1229107,1308916,7340,1103⟩
    ⟨1027201,1232402,1312524,1312680,1312514,1232363,1312514,7356,1105⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg350 : Path ⟨1027201,1232402,1312524,1312680,1312514,1232363,1312514,7356,1105⟩
    ⟨1030001,1235746,1316109,1316265,1316084,1235729,1316109,7375,1109⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg351 : Path ⟨1030001,1235746,1316109,1316265,1316084,1235729,1316109,7375,1109⟩
    ⟨1032801,1239148,1319688,1319785,1319689,1239139,1319688,7395,1110⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg352 : Path ⟨1032801,1239148,1319688,1319785,1319689,1239139,1319688,7395,1110⟩
    ⟨1035601,1242496,1323282,1323370,1323287,1242527,1323287,7410,1112⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg353 : Path ⟨1035601,1242496,1323282,1323370,1323287,1242527,1323287,7410,1112⟩
    ⟨1038401,1245862,1326849,1326935,1326864,1245893,1326849,7433,1116⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg354 : Path ⟨1038401,1245862,1326849,1326935,1326864,1245893,1326849,7433,1116⟩
    ⟨1041201,1249208,1330446,1330510,1330448,1249237,1330448,7452,1119⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg355 : Path ⟨1041201,1249208,1330446,1330510,1330448,1249237,1330448,7452,1119⟩
    ⟨1044001,1252534,1334064,1334070,1334053,1252493,1334053,7471,1120⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg356 : Path ⟨1044001,1252534,1334064,1334070,1334053,1252493,1334053,7471,1120⟩
    ⟨1046801,1255918,1337619,1337665,1337623,1255892,1337619,7491,1122⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg357 : Path ⟨1046801,1255918,1337619,1337665,1337623,1255892,1337619,7491,1122⟩
    ⟨1049601,1259194,1341213,1341320,1341214,1259137,1341214,7512,1124⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg358 : Path ⟨1049601,1259194,1341213,1341320,1341214,1259137,1341214,7512,1124⟩
    ⟨1052401,1262512,1344834,1344855,1344826,1262591,1344826,7532,1125⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg359 : Path ⟨1052401,1262512,1344834,1344855,1344826,1262591,1344826,7532,1125⟩
    ⟨1055201,1265876,1348413,1348440,1348417,1265902,1348413,7550,1127⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg360 : Path ⟨1055201,1265876,1348413,1348440,1348417,1265902,1348413,7550,1127⟩
    ⟨1058001,1269166,1352031,1352050,1352022,1269169,1352031,7569,1129⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg361 : Path ⟨1058001,1269166,1352031,1352050,1352022,1269169,1352031,7569,1129⟩
    ⟨1060801,1272568,1355571,1355620,1355557,1272557,1355557,7593,1131⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg362 : Path ⟨1060801,1272568,1355571,1355620,1355557,1272557,1355557,7593,1131⟩
    ⟨1063601,1275962,1359144,1359165,1359162,1275923,1359144,7610,1133⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg363 : Path ⟨1063601,1275962,1359144,1359165,1359162,1275923,1359144,7610,1133⟩
    ⟨1066401,1279298,1362732,1362760,1362718,1279322,1279322,7630,1136⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg364 : Path ⟨1066401,1279298,1362732,1362760,1362718,1279322,1279322,7630,1136⟩
    ⟨1069201,1282676,1366299,1366325,1366316,1282688,1366316,7650,1137⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg365 : Path ⟨1069201,1282676,1366299,1366325,1366316,1282688,1366316,7650,1137⟩
    ⟨1072001,1286002,1369908,1369935,1369879,1285988,1369908,7668,1138⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg366 : Path ⟨1072001,1286002,1369908,1369935,1369879,1285988,1369908,7668,1138⟩
    ⟨1074801,1289354,1373469,1373520,1373477,1289321,1373477,7690,1140⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg367 : Path ⟨1074801,1289354,1373469,1373520,1373477,1289321,1373477,7690,1140⟩
    ⟨1077601,1292692,1377078,1377085,1377068,1292533,1377068,7711,1143⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg368 : Path ⟨1077601,1292692,1377078,1377085,1377068,1292533,1377068,7711,1143⟩
    ⟨1080401,1296136,1380594,1380645,1380589,1296097,1380594,7733,1143⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg369 : Path ⟨1080401,1296136,1380594,1380645,1380589,1296097,1380594,7733,1143⟩
    ⟨1083201,1299482,1384161,1384230,1384173,1299496,1384161,7754,1145⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg370 : Path ⟨1083201,1299482,1384161,1384230,1384173,1299496,1384161,7754,1145⟩
    ⟨1086001,1302838,1387731,1387895,1387729,1302829,1387729,7764,1147⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg371 : Path ⟨1086001,1302838,1387731,1387895,1387729,1302829,1387729,7764,1147⟩
    ⟨1088801,1306174,1391316,1391525,1391313,1306118,1391316,7778,1150⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg372 : Path ⟨1088801,1306174,1391316,1391525,1391313,1306118,1391316,7778,1150⟩
    ⟨1091601,1309514,1394907,1395070,1394918,1309517,1394918,7802,1153⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg373 : Path ⟨1091601,1309514,1394907,1395070,1394918,1309517,1394918,7802,1153⟩
    ⟨1094401,1312894,1398522,1398570,1398537,1312817,1398537,7820,1156⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg374 : Path ⟨1094401,1312894,1398522,1398570,1398537,1312817,1398537,7820,1156⟩
    ⟨1097201,1316302,1402098,1402120,1402093,1316282,1402098,7837,1158⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg375 : Path ⟨1097201,1316302,1402098,1402120,1402093,1316282,1402098,7837,1158⟩
    ⟨1100001,1319684,1405671,1405680,1405663,1319659,1405671,7856,1163⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg376 : Path ⟨1100001,1319684,1405671,1405680,1405663,1319659,1405671,7856,1163⟩
    ⟨1102801,1323004,1409253,1409315,1409212,1322981,1409212,7875,1165⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg377 : Path ⟨1102801,1323004,1409253,1409315,1409212,1322981,1409212,7875,1165⟩
    ⟨1105601,1326446,1412802,1412820,1412824,1326413,1412824,7893,1171⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg378 : Path ⟨1105601,1326446,1412802,1412820,1412824,1326413,1412824,7893,1171⟩
    ⟨1108401,1329826,1416366,1416430,1416352,1329779,1329779,7911,1174⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg379 : Path ⟨1108401,1329826,1416366,1416430,1416352,1329779,1329779,7911,1174⟩
    ⟨1111201,1333138,1419987,1419995,1419999,1333057,1419999,7930,1175⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg380 : Path ⟨1111201,1333138,1419987,1419995,1419999,1333057,1419999,7930,1175⟩
    ⟨1114001,1336508,1423518,1423620,1423534,1336511,1423534,7951,1177⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg381 : Path ⟨1114001,1336508,1423518,1423620,1423534,1336511,1423534,7951,1177⟩
    ⟨1116801,1339858,1427076,1427275,1427069,1339789,1427076,7969,1182⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg382 : Path ⟨1116801,1339858,1427076,1427275,1427069,1339789,1427076,7969,1182⟩
    ⟨1119601,1343126,1430724,1430840,1430723,1343144,1430723,7987,1185⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg383 : Path ⟨1119601,1343126,1430724,1430840,1430723,1343144,1430723,7987,1185⟩
    ⟨1122401,1346558,1434288,1434345,1434279,1346543,1434288,8011,1189⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg384 : Path ⟨1122401,1346558,1434288,1434345,1434279,1346543,1434288,8011,1189⟩
    ⟨1125201,1349918,1437861,1437935,1437863,1349909,1437861,8028,1191⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg385 : Path ⟨1125201,1349918,1437861,1437935,1437863,1349909,1437861,8028,1191⟩
    ⟨1128001,1353214,1441452,1441570,1441454,1353187,1441454,8048,1193⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg386 : Path ⟨1128001,1353214,1441452,1441570,1441454,1353187,1441454,8048,1193⟩
    ⟨1130801,1356536,1445058,1445160,1445038,1356487,1445038,8067,1195⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg387 : Path ⟨1130801,1356536,1445058,1445160,1445038,1356487,1445038,8067,1195⟩
    ⟨1133601,1359922,1448661,1448660,1448657,1359611,1448661,8093,1200⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg388 : Path ⟨1133601,1359922,1448661,1448660,1448657,1359611,1448661,8093,1200⟩
    ⟨1136401,1363304,1452189,1452230,1452199,1363219,1452199,8119,1204⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg389 : Path ⟨1136401,1363304,1452189,1452230,1452199,1363219,1452199,8119,1204⟩
    ⟨1139201,1366682,1455756,1455795,1455748,1366684,1455756,8141,1206⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg390 : Path ⟨1139201,1366682,1455756,1455795,1455748,1366684,1455756,8141,1206⟩
    ⟨1142001,1370006,1459371,1459380,1459367,1369973,1459371,8157,1209⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg391 : Path ⟨1142001,1370006,1459371,1459380,1459367,1369973,1459371,8157,1209⟩
    ⟨1144801,1373308,1462962,1462990,1462972,1373306,1462972,8179,1210⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg392 : Path ⟨1144801,1373308,1462962,1462990,1462972,1373306,1462972,8179,1210⟩
    ⟨1147601,1376698,1466529,1466535,1466528,1376749,1466529,8198,1213⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg393 : Path ⟨1147601,1376698,1466529,1466535,1466528,1376749,1466529,8198,1213⟩
    ⟨1150401,1380076,1470063,1470140,1470049,1380137,1380137,8225,1219⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg394 : Path ⟨1150401,1380076,1470063,1470140,1470049,1380137,1380137,8225,1219⟩
    ⟨1153201,1383428,1473657,1473685,1473661,1383437,1473661,8249,1222⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg395 : Path ⟨1153201,1383428,1473657,1473685,1473661,1383437,1473661,8249,1222⟩
    ⟨1156001,1386806,1477239,1477265,1477231,1386737,1477239,8265,1224⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg396 : Path ⟨1156001,1386806,1477239,1477265,1477231,1386737,1477239,8265,1224⟩
    ⟨1158801,1390154,1480818,1480870,1480829,1389971,1480829,8283,1225⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg397 : Path ⟨1158801,1390154,1480818,1480870,1480829,1389971,1480829,8283,1225⟩
    ⟨1161601,1393492,1484403,1484430,1484413,1393447,1484413,8305,1229⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg398 : Path ⟨1161601,1393492,1484403,1484430,1484413,1393447,1484413,8305,1229⟩
    ⟨1164401,1396846,1487994,1488000,1488004,1396769,1487994,8325,1233⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg399 : Path ⟨1164401,1396846,1487994,1488000,1488004,1396769,1487994,8325,1233⟩
    ⟨1167201,1400236,1491549,1491585,1491553,1400212,1491549,8343,1236⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg400 : Path ⟨1167201,1400236,1491549,1491585,1491553,1400212,1491549,8343,1236⟩
    ⟨1170001,1403546,1495161,1495160,1495165,1403567,1495165,8366,1240⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg401 : Path ⟨1170001,1403546,1495161,1495160,1495165,1403567,1495165,8366,1240⟩
    ⟨1172801,1406858,1498749,1498775,1498742,1406878,1498749,8387,1246⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg402 : Path ⟨1172801,1406858,1498749,1498775,1498742,1406878,1498749,8387,1246⟩
    ⟨1175601,1410176,1502331,1502430,1502326,1410079,1502326,8403,1247⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg403 : Path ⟨1175601,1410176,1502331,1502430,1502326,1410079,1502326,8403,1247⟩
    ⟨1178401,1413508,1505916,1506020,1505917,1413511,1505917,8422,1251⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg404 : Path ⟨1178401,1413508,1505916,1506020,1505917,1413511,1505917,8422,1251⟩
    ⟨1181201,1416848,1509534,1509555,1509529,1416767,1509534,8443,1254⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg405 : Path ⟨1181201,1416848,1509534,1509555,1509529,1416767,1509534,8443,1254⟩
    ⟨1184001,1420228,1513104,1513105,1513106,1420177,1513104,8466,1259⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg406 : Path ⟨1184001,1420228,1513104,1513105,1513106,1420177,1513104,8466,1259⟩
    ⟨1186801,1423484,1516677,1516775,1516697,1423532,1516697,8490,1261⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg407 : Path ⟨1186801,1423484,1516677,1516775,1516697,1423532,1516697,8490,1261⟩
    ⟨1189601,1426778,1520313,1520375,1520316,1426777,1520313,8506,1261⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg408 : Path ⟨1189601,1426778,1520313,1520375,1520316,1426777,1520313,8506,1261⟩
    ⟨1192401,1430186,1523886,1523920,1523872,1430143,1,8524,1265⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg409 : Path ⟨1192401,1430186,1523886,1523920,1523872,1430143,1,8524,1265⟩
    ⟨1195201,1433554,1527453,1527490,1527449,1433498,1527449,8546,1267⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg410 : Path ⟨1195201,1433554,1527453,1527490,1527449,1433498,1527449,8546,1267⟩
    ⟨1198001,1436912,1531002,1531085,1531019,1436941,1531002,8570,1269⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg411 : Path ⟨1198001,1436912,1531002,1531085,1531019,1436941,1531002,8570,1269⟩
    ⟨1200801,1440268,1534596,1534630,1534582,1440263,1440263,8595,1273⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg412 : Path ⟨1200801,1440268,1534596,1534630,1534582,1440263,1440263,8595,1273⟩
    ⟨1203601,1443646,1538157,1538215,1538152,1443629,1538152,8613,1276⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg413 : Path ⟨1203601,1443646,1538157,1538215,1538152,1443629,1538152,8613,1276⟩
    ⟨1206401,1447052,1541718,1541780,1541722,1447006,1541718,8631,1278⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg414 : Path ⟨1206401,1447052,1541718,1541780,1541722,1447006,1541718,8631,1278⟩
    ⟨1209201,1450424,1545306,1545340,1545292,1450427,1450427,8649,1280⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg415 : Path ⟨1209201,1450424,1545306,1545340,1545292,1450427,1450427,8649,1280⟩
    ⟨1212001,1453832,1548861,1548900,1548869,1453793,1548869,8666,1285⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg416 : Path ⟨1212001,1453832,1548861,1548900,1548869,1453793,1548869,8666,1285⟩
    ⟨1214801,1457236,1552434,1552435,1552432,1457093,1552434,8690,1289⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg417 : Path ⟨1214801,1457236,1552434,1552435,1552432,1457093,1552434,8690,1289⟩
    ⟨1217601,1460546,1556004,1556055,1556009,1460558,1556004,8712,1293⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg418 : Path ⟨1217601,1460546,1556004,1556055,1556009,1460558,1556004,8712,1293⟩
    ⟨1220401,1463926,1559592,1559600,1559586,1463869,1463869,8733,1295⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg419 : Path ⟨1220401,1463926,1559592,1559600,1559586,1463869,1463869,8733,1295⟩
    ⟨1223201,1467248,1563159,1563245,1563149,1467301,1563159,8748,1299⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg420 : Path ⟨1223201,1467248,1563159,1563245,1563149,1467301,1563159,8748,1299⟩
    ⟨1226001,1470556,1566753,1566880,1566754,1470568,1566754,8766,1302⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg421 : Path ⟨1226001,1470556,1566753,1566880,1566754,1470568,1566754,8766,1302⟩
    ⟨1228801,1473796,1570383,1570510,1570387,1473769,1570387,8789,1304⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg422 : Path ⟨1228801,1473796,1570383,1570510,1570387,1473769,1570387,8789,1304⟩
    ⟨1231601,1477124,1573977,1574075,1573992,1477102,1573977,8812,1310⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg423 : Path ⟨1231601,1477124,1573977,1574075,1573992,1477102,1573977,8812,1310⟩
    ⟨1234401,1480474,1577553,1577660,1577562,1480391,1577562,8835,1313⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg424 : Path ⟨1234401,1480474,1577553,1577660,1577562,1480391,1577562,8835,1313⟩
    ⟨1237201,1483766,1581162,1581250,1581167,1483768,1581167,8858,1318⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg425 : Path ⟨1237201,1483766,1581162,1581250,1581167,1483768,1581167,8858,1318⟩
    ⟨1240001,1487054,1584762,1584900,1584779,1486991,1584762,8874,1321⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg426 : Path ⟨1240001,1487054,1584762,1584900,1584779,1486991,1584762,8874,1321⟩
    ⟨1242801,1490434,1588371,1588430,1588349,1490401,1588349,8890,1323⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg427 : Path ⟨1242801,1490434,1588371,1588430,1588349,1490401,1588349,8890,1323⟩
    ⟨1245601,1493836,1591923,1591950,1591919,1493866,1591919,8917,1329⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg428 : Path ⟨1245601,1493836,1591923,1591950,1591919,1493866,1591919,8917,1329⟩
    ⟨1248401,1497184,1595502,1595550,1595538,1497067,1595538,8933,1330⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg429 : Path ⟨1248401,1497184,1595502,1595550,1595538,1497067,1595538,8933,1330⟩
    ⟨1251201,1500494,1599126,1599145,1599101,1500532,1599126,8950,1332⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg430 : Path ⟨1251201,1500494,1599126,1599145,1599101,1500532,1599126,8950,1332⟩
    ⟨1254001,1503872,1602684,1602720,1602643,1503931,1,8974,1335⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg431 : Path ⟨1254001,1503872,1602684,1602720,1602643,1503931,1,8974,1335⟩
    ⟨1256801,1507238,1606242,1606295,1606248,1507231,1606242,8997,1339⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg432 : Path ⟨1256801,1507238,1606242,1606295,1606248,1507231,1606242,8997,1339⟩
    ⟨1259601,1510624,1609833,1609830,1609832,1510553,1609833,9016,1342⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg433 : Path ⟨1259601,1510624,1609833,1609830,1609832,1510553,1609833,9016,1342⟩
    ⟨1262401,1513966,1613403,1613415,1613402,1513963,1613402,9041,1348⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg434 : Path ⟨1262401,1513966,1613403,1613415,1613402,1513963,1613402,9041,1348⟩
    ⟨1265201,1517326,1616991,1617005,1616986,1517318,1616991,9057,1350⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg435 : Path ⟨1265201,1517326,1616991,1617005,1616986,1517318,1616991,9057,1350⟩
    ⟨1268001,1520642,1620588,1620605,1620577,1520684,1620577,9074,1351⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg436 : Path ⟨1268001,1520642,1620588,1620605,1620577,1520684,1620577,9074,1351⟩
    ⟨1270801,1523986,1624167,1624220,1624154,1523929,1624154,9093,1356⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg437 : Path ⟨1270801,1523986,1624167,1624220,1624154,1523929,1624154,9093,1356⟩
    ⟨1273601,1527298,1627764,1627795,1627766,1527229,1627764,9117,1361⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg438 : Path ⟨1273601,1527298,1627764,1627795,1627766,1527229,1627764,9117,1361⟩
    ⟨1276401,1530664,1631319,1631370,1631322,1530661,1,9143,1362⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg439 : Path ⟨1276401,1530664,1631319,1631370,1631322,1530661,1,9143,1362⟩
    ⟨1279201,1533986,1634928,1634975,1634941,1533983,1634941,9156,1362⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg440 : Path ⟨1279201,1533986,1634928,1634975,1634941,1533983,1634941,9156,1362⟩
    ⟨1282001,1537366,1638489,1638545,1638497,1537448,1638489,9175,1366⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg441 : Path ⟨1282001,1537366,1638489,1638545,1638497,1537448,1638489,9175,1366⟩
    ⟨1284801,1540702,1642092,1642115,1642088,1540627,1642092,9199,1370⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg442 : Path ⟨1284801,1540702,1642092,1642115,1642088,1540627,1642092,9199,1370⟩
    ⟨1287601,1544162,1645626,1645655,1645651,1544059,1645651,9216,1373⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg443 : Path ⟨1287601,1544162,1645626,1645655,1645651,1544059,1645651,9216,1373⟩
    ⟨1290401,1547506,1649181,1649285,1649158,1547557,1649181,9236,1377⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg444 : Path ⟨1290401,1547506,1649181,1649285,1649158,1547557,1649181,9236,1377⟩
    ⟨1293201,1550774,1652799,1652900,1652791,1550747,1652799,9260,1383⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg445 : Path ⟨1293201,1550774,1652799,1652900,1652791,1550747,1652799,9260,1383⟩
    ⟨1296001,1554164,1656372,1656430,1656368,1554157,1656368,9283,1387⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg446 : Path ⟨1296001,1554164,1656372,1656430,1656368,1554157,1656368,9283,1387⟩
    ⟨1298801,1557608,1659927,1659930,1659931,1557611,1659927,9304,1387⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg447 : Path ⟨1298801,1557608,1659927,1659930,1659931,1557611,1659927,9304,1387⟩
    ⟨1301601,1560956,1663512,1663540,1663487,1560911,1663487,9322,1388⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg448 : Path ⟨1301601,1560956,1663512,1663540,1663487,1560911,1663487,9322,1388⟩
    ⟨1304401,1564342,1667058,1667105,1667071,1564354,1667071,9343,1392⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg449 : Path ⟨1304401,1564342,1667058,1667105,1667071,1564354,1667071,9343,1392⟩
    ⟨1307201,1567676,1670664,1670695,1670669,1567621,1670664,9361,1393⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg450 : Path ⟨1307201,1567676,1670664,1670695,1670669,1567621,1670664,9361,1393⟩
    ⟨1310001,1570952,1674261,1674330,1674239,1570943,1674261,9384,1396⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg451 : Path ⟨1310001,1570952,1674261,1674330,1674239,1570943,1674261,9384,1396⟩
    ⟨1312801,1574302,1677852,1677875,1677872,1574243,1677872,9406,1399⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg452 : Path ⟨1312801,1574302,1677852,1677875,1677872,1574243,1677872,9406,1399⟩
    ⟨1315601,1577672,1681431,1681445,1681428,1577686,1681431,9425,1401⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg453 : Path ⟨1315601,1577672,1681431,1681445,1681428,1577686,1681431,9425,1401⟩
    ⟨1318401,1581038,1685028,1685025,1685019,1581074,1685028,9437,1403⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg454 : Path ⟨1318401,1581038,1685028,1685025,1685019,1581074,1685028,9437,1403⟩
    ⟨1321201,1584452,1688562,1688625,1688554,1584407,1688554,9456,1405⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg455 : Path ⟨1321201,1584452,1688562,1688625,1688554,1584407,1688554,9456,1405⟩
    ⟨1324001,1587758,1692171,1692185,1692166,1587806,1692171,9478,1408⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg456 : Path ⟨1324001,1587758,1692171,1692185,1692166,1587806,1692171,9478,1408⟩
    ⟨1326801,1591078,1695774,1695780,1695771,1591106,1695774,9498,1412⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg457 : Path ⟨1326801,1591078,1695774,1695780,1695771,1591106,1695774,9498,1412⟩
    ⟨1329601,1594396,1699368,1699390,1699362,1594406,1,9517,1413⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg458 : Path ⟨1329601,1594396,1699368,1699390,1699362,1594406,1,9517,1413⟩
    ⟨1332401,1597718,1702977,1703005,1702974,1597739,1702977,9529,1415⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg459 : Path ⟨1332401,1597718,1702977,1703005,1702974,1597739,1702977,9529,1415⟩
    ⟨1335201,1601062,1706562,1706590,1706558,1601039,1706558,9549,1417⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg460 : Path ⟨1335201,1601062,1706562,1706590,1706558,1601039,1706558,9549,1417⟩
    ⟨1338001,1604464,1710138,1710145,1710128,1604317,1710128,9567,1420⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg461 : Path ⟨1338001,1604464,1710138,1710145,1710128,1604317,1710128,9567,1420⟩
    ⟨1340801,1607804,1713711,1713735,1713712,1607738,1713711,9590,1423⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg462 : Path ⟨1340801,1607804,1713711,1713735,1713712,1607738,1713711,9590,1423⟩
    ⟨1343601,1611152,1717299,1717310,1717268,1611214,1717268,9608,1424⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg463 : Path ⟨1343601,1611152,1717299,1717310,1717268,1611214,1717268,9608,1424⟩
    ⟨1346401,1614488,1720863,1720905,1720838,1614547,1720838,9633,1428⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg464 : Path ⟨1346401,1614488,1720863,1720905,1720838,1614547,1720838,9633,1428⟩
    ⟨1349201,1617848,1724448,1724465,1724464,1617803,1724448,9653,1430⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg465 : Path ⟨1349201,1617848,1724448,1724465,1724464,1617803,1724448,9653,1430⟩
    ⟨1352001,1621238,1728024,1728025,1728013,1621213,1728024,9673,1434⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg466 : Path ⟨1352001,1621238,1728024,1728025,1728013,1621213,1728024,9673,1434⟩
    ⟨1354801,1624544,1731621,1731640,1731639,1624568,1731639,9689,1435⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg467 : Path ⟨1354801,1624544,1731621,1731640,1731639,1624568,1731639,9689,1435⟩
    ⟨1357601,1627918,1735194,1735215,1735202,1627813,1735194,9712,1442⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg468 : Path ⟨1357601,1627918,1735194,1735215,1735202,1627813,1735194,9712,1442⟩
    ⟨1360401,1631402,1738716,1738720,1738688,1631443,1631443,9733,1448⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg469 : Path ⟨1360401,1631402,1738716,1738720,1738688,1631443,1631443,9733,1448⟩
    ⟨1363201,1634882,1742232,1742265,1742223,1634908,1634908,9751,1449⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg470 : Path ⟨1363201,1634882,1742232,1742265,1742223,1634908,1634908,9751,1449⟩
    ⟨1366001,1638326,1745784,1745790,1745786,1638263,1745784,9770,1451⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg471 : Path ⟨1366001,1638326,1745784,1745790,1745786,1638263,1745784,9770,1451⟩
    ⟨1368801,1641646,1749351,1749430,1749363,1641662,1749363,9788,1452⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg472 : Path ⟨1368801,1641646,1749351,1749430,1749363,1641662,1749363,9788,1452⟩
    ⟨1371601,1645034,1752948,1752980,1752954,1645006,1752954,9803,1459⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg473 : Path ⟨1371601,1645034,1752948,1752980,1752954,1645006,1752954,9803,1459⟩
    ⟨1374401,1648384,1756536,1756560,1756531,1648394,1756536,9820,1460⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg474 : Path ⟨1374401,1648384,1756536,1756560,1756531,1648394,1756536,9820,1460⟩
    ⟨1377201,1651808,1760082,1760130,1760087,1651771,1760082,9838,1465⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg475 : Path ⟨1377201,1651808,1760082,1760130,1760087,1651771,1760082,9838,1465⟩
    ⟨1380001,1655188,1763658,1763690,1763664,1655093,1763664,9857,1466⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg476 : Path ⟨1380001,1655188,1763658,1763690,1763664,1655093,1763664,9857,1466⟩
    ⟨1382801,1658546,1767222,1767255,1767227,1658437,1767222,9885,1469⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg477 : Path ⟨1382801,1658546,1767222,1767255,1767227,1658437,1767222,9885,1469⟩
    ⟨1385601,1661894,1770816,1770820,1770811,1661902,1770811,9904,1470⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg478 : Path ⟨1385601,1661894,1770816,1770820,1770811,1661902,1770811,9904,1470⟩
    ⟨1388401,1665226,1774386,1774430,1774374,1665191,1665191,9929,1475⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg479 : Path ⟨1388401,1665226,1774386,1774430,1774374,1665191,1665191,9929,1475⟩
    ⟨1391201,1668602,1777956,1778005,1777951,1668601,1777956,9946,1479⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg480 : Path ⟨1391201,1668602,1777956,1778005,1777951,1668601,1777956,9946,1479⟩
    ⟨1394001,1671952,1781532,1781580,1781521,1671934,1781532,9972,1486⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg481 : Path ⟨1394001,1671952,1781532,1781580,1781521,1671934,1781532,9972,1486⟩
    ⟨1396801,1675288,1785123,1785135,1785126,1675322,1785126,9994,1489⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg482 : Path ⟨1396801,1675288,1785123,1785135,1785126,1675322,1785126,9994,1489⟩
    ⟨1399601,1678694,1788657,1788705,1788647,1678787,1788657,10019,1493⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg483 : Path ⟨1399601,1678694,1788657,1788705,1788647,1678787,1788657,10019,1493⟩
    ⟨1402401,1682038,1792239,1792295,1792252,1681933,1792252,10041,1498⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg484 : Path ⟨1402401,1682038,1792239,1792295,1792252,1681933,1792252,10041,1498⟩
    ⟨1405201,1685462,1795806,1795820,1795801,1685398,1795801,10062,1503⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg485 : Path ⟨1405201,1685462,1795806,1795820,1795801,1685398,1795801,10062,1503⟩
    ⟨1408001,1688842,1799379,1799390,1799364,1688852,1799379,10079,1507⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg486 : Path ⟨1408001,1688842,1799379,1799390,1799364,1688852,1799379,10079,1507⟩
    ⟨1410801,1692238,1802931,1802960,1802899,1692317,1802931,10099,1510⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg487 : Path ⟨1410801,1692238,1802931,1802960,1802899,1692317,1802931,10099,1510⟩
    ⟨1413601,1695598,1806513,1806565,1806511,1695419,1806511,10116,1513⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg488 : Path ⟨1413601,1695598,1806513,1806565,1806511,1695419,1806511,10116,1513⟩
    ⟨1416401,1698958,1810098,1810120,1810102,1698961,1810098,10135,1517⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg489 : Path ⟨1416401,1698958,1810098,1810120,1810102,1698961,1810098,10135,1517⟩
    ⟨1419201,1702294,1813659,1813760,1813651,1702261,1813659,10155,1520⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg490 : Path ⟨1419201,1702294,1813659,1813760,1813651,1702261,1813659,10155,1520⟩
    ⟨1422001,1705708,1817229,1817305,1817221,1705649,1817221,10170,1524⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg491 : Path ⟨1422001,1705708,1817229,1817305,1817221,1705649,1817221,10170,1524⟩
    ⟨1424801,1709044,1820841,1820860,1820833,1708993,1820841,10189,1528⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg492 : Path ⟨1424801,1709044,1820841,1820860,1820833,1708993,1820841,10189,1528⟩
    ⟨1427601,1712356,1824426,1824470,1824459,1712227,1824459,10209,1529⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg493 : Path ⟨1427601,1712356,1824426,1824470,1824459,1712227,1824459,10209,1529⟩
    ⟨1430401,1715684,1828011,1828055,1828022,1715593,1828022,10236,1537⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg494 : Path ⟨1430401,1715684,1828011,1828055,1828022,1715593,1828022,10236,1537⟩
    ⟨1433201,1718968,1831623,1831625,1831613,1718981,1831623,10264,1539⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg495 : Path ⟨1433201,1718968,1831623,1831625,1831613,1718981,1831623,10264,1539⟩
    ⟨1436001,1722352,1835199,1835200,1835183,1722358,1835183,10279,1541⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg496 : Path ⟨1436001,1722352,1835199,1835200,1835183,1722358,1835183,10279,1541⟩
    ⟨1438801,1725656,1838802,1838810,1838809,1725658,1838809,10297,1544⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg497 : Path ⟨1438801,1725656,1838802,1838810,1838809,1725658,1838809,10297,1544⟩
    ⟨1441601,1729024,1842339,1842440,1842323,1728947,1842339,10321,1548⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg498 : Path ⟨1441601,1729024,1842339,1842440,1842323,1728947,1842339,10321,1548⟩
    ⟨1444401,1732426,1845909,1845960,1845893,1732412,1845893,10343,1549⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg499 : Path ⟨1444401,1732426,1845909,1845960,1845893,1732412,1845893,10343,1549⟩
    ⟨1447201,1735814,1849491,1849510,1849484,1735844,1849484,10358,1552⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg500 : Path ⟨1447201,1735814,1849491,1849510,1849484,1735844,1849484,10358,1552⟩
    ⟨1450001,1739176,1853067,1853095,1853061,1739089,1853067,10380,1555⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg501 : Path ⟨1450001,1739176,1853067,1853095,1853061,1739089,1853067,10380,1555⟩
    ⟨1452801,1742582,1856634,1856650,1856638,1742543,1856638,10394,1557⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg502 : Path ⟨1452801,1742582,1856634,1856650,1856638,1742543,1856638,10394,1557⟩
    ⟨1455601,1745918,1860228,1860245,1860229,1745887,1860229,10413,1562⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg503 : Path ⟨1455601,1745918,1860228,1860245,1860229,1745887,1860229,10413,1562⟩
    ⟨1458401,1749322,1863777,1863815,1863806,1749253,1863777,10430,1566⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg504 : Path ⟨1458401,1749322,1863777,1863815,1863806,1749253,1863777,10430,1566⟩
    ⟨1461201,1752662,1867347,1867420,1867362,1752619,1867347,10454,1571⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg505 : Path ⟨1461201,1752662,1867347,1867420,1867362,1752619,1867347,10454,1571⟩
    ⟨1464001,1755988,1870947,1871000,1870946,1756051,1870946,10471,1572⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg506 : Path ⟨1464001,1755988,1870947,1871000,1870946,1756051,1870946,10471,1572⟩
    ⟨1466801,1759336,1874544,1874610,1874551,1759384,1874551,10483,1574⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg507 : Path ⟨1466801,1759336,1874544,1874610,1874551,1759384,1874551,10483,1574⟩
    ⟨1469601,1762676,1878132,1878170,1878128,1762706,1878128,10509,1580⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg508 : Path ⟨1469601,1762676,1878132,1878170,1878128,1762706,1878128,10509,1580⟩
    ⟨1472401,1766078,1881708,1881715,1881698,1766017,1881698,10528,1586⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg509 : Path ⟨1472401,1766078,1881708,1881715,1881698,1766017,1881698,10528,1586⟩
    ⟨1475201,1769434,1885278,1885320,1885268,1769317,1885268,10547,1590⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg510 : Path ⟨1475201,1769434,1885278,1885320,1885268,1769317,1885268,10547,1590⟩
    ⟨1478001,1772776,1888839,1888925,1888852,1772782,1888852,10567,1591⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg511 : Path ⟨1478001,1772776,1888839,1888925,1888852,1772782,1888852,10567,1591⟩
    ⟨1480801,1776094,1892472,1892500,1892471,1776071,1892471,10581,1592⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg512 : Path ⟨1480801,1776094,1892472,1892500,1892471,1776071,1892471,10581,1592⟩
    ⟨1483601,1779392,1896072,1896105,1896076,1779371,1896072,10604,1596⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg513 : Path ⟨1483601,1779392,1896072,1896105,1896076,1779371,1896072,10604,1596⟩
    ⟨1486401,1782806,1899633,1899635,1899632,1782814,1899633,10627,1599⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg514 : Path ⟨1486401,1782806,1899633,1899635,1899632,1782814,1899633,10627,1599⟩
    ⟨1489201,1786184,1903209,1903220,1903202,1786136,1903202,10642,1602⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg515 : Path ⟨1489201,1786184,1903209,1903220,1903202,1786136,1903202,10642,1602⟩
    ⟨1492001,1789594,1906749,1906775,1906758,1789447,1906749,10667,1605⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg516 : Path ⟨1492001,1789594,1906749,1906775,1906758,1789447,1906749,10667,1605⟩
    ⟨1494801,1792996,1910316,1910335,1910307,1792901,1910316,10685,1608⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg517 : Path ⟨1494801,1792996,1910316,1910335,1910307,1792901,1910316,10685,1608⟩
    ⟨1497601,1796308,1913892,1913940,1913898,1796311,1913898,10707,1611⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg518 : Path ⟨1497601,1796308,1913892,1913940,1913898,1796311,1913898,10707,1611⟩
    ⟨1500401,1799606,1917474,1917570,1917482,1799666,1917474,10732,1616⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg519 : Path ⟨1500401,1799606,1917474,1917570,1917482,1799666,1917474,10732,1616⟩
    ⟨1503201,1802992,1921056,1921135,1921031,1802977,1921056,10749,1618⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg520 : Path ⟨1503201,1802992,1921056,1921135,1921031,1802977,1921056,10749,1618⟩
    ⟨1506001,1806262,1924698,1924735,1924664,1806244,1924664,10766,1620⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg521 : Path ⟨1506001,1806262,1924698,1924735,1924664,1806244,1924664,10766,1620⟩
    ⟨1508801,1809646,1928268,1928265,1928262,1809676,1928268,10789,1622⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg522 : Path ⟨1508801,1809646,1928268,1928265,1928262,1809676,1928268,10789,1622⟩
    ⟨1511601,1813006,1931829,1931880,1931832,1813009,1813009,10807,1626⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg523 : Path ⟨1511601,1813006,1931829,1931880,1931832,1813009,1813009,10807,1626⟩
    ⟨1514401,1816384,1935402,1935405,1935409,1816397,1935409,10833,1630⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg524 : Path ⟨1514401,1816384,1935402,1935405,1935409,1816397,1935409,10833,1630⟩
    ⟨1517201,1819786,1938966,1938965,1938937,1819796,1938966,10855,1633⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg525 : Path ⟨1517201,1819786,1938966,1938965,1938937,1819796,1938966,10855,1633⟩
    ⟨1520001,1823114,1942533,1942600,1942542,1823063,1942542,10873,1635⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg526 : Path ⟨1520001,1823114,1942533,1942600,1942542,1823063,1942542,10873,1635⟩
    ⟨1522801,1826486,1946103,1946220,1946084,1826506,1946084,10886,1636⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg527 : Path ⟨1522801,1826486,1946103,1946220,1946084,1826506,1946084,10886,1636⟩
    ⟨1525601,1829822,1949736,1949745,1949738,1829773,1949736,10902,1640⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg528 : Path ⟨1525601,1829822,1949736,1949745,1949738,1829773,1949736,10902,1640⟩
    ⟨1528401,1833164,1953312,1953335,1953308,1833172,1953312,10924,1644⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg529 : Path ⟨1528401,1833164,1953312,1953335,1953308,1833172,1953312,10924,1644⟩
    ⟨1531201,1836554,1956888,1956900,1956892,1836571,1956892,10941,1647⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg530 : Path ⟨1531201,1836554,1956888,1956900,1956892,1836571,1956892,10941,1647⟩
    ⟨1534001,1839868,1960476,1960525,1960469,1839893,1960476,10959,1650⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg531 : Path ⟨1534001,1839868,1960476,1960525,1960469,1839893,1960476,10959,1650⟩
    ⟨1536801,1843244,1964061,1964080,1964067,1843259,1964061,10975,1652⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg532 : Path ⟨1536801,1843244,1964061,1964080,1964067,1843259,1964061,10975,1652⟩
    ⟨1539601,1846604,1967649,1967650,1967651,1846592,1967651,10995,1656⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg533 : Path ⟨1539601,1846604,1967649,1967650,1967651,1846592,1967651,10995,1656⟩
    ⟨1542401,1849948,1971213,1971245,1971214,1849903,1971213,11022,1661⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg534 : Path ⟨1542401,1849948,1971213,1971245,1971214,1849903,1971213,11022,1661⟩
    ⟨1545201,1853266,1974801,1974840,1974798,1853269,1974801,11044,1665⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg535 : Path ⟨1545201,1853266,1974801,1974840,1974798,1853269,1974801,11044,1665⟩
    ⟨1548001,1856558,1978428,1978470,1978424,1856503,1978424,11054,1667⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg536 : Path ⟨1548001,1856558,1978428,1978470,1978424,1856503,1978424,11054,1667⟩
    ⟨1550801,1859906,1982013,1982015,1981987,1859869,1982013,11083,1670⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg537 : Path ⟨1550801,1859906,1982013,1982015,1981987,1859869,1982013,11083,1670⟩
    ⟨1553601,1863272,1985571,1985600,1985543,1863356,1985571,11103,1671⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg538 : Path ⟨1553601,1863272,1985571,1985600,1985543,1863356,1985571,11103,1671⟩
    ⟨1556401,1866596,1989174,1989210,1989176,1866601,1989176,11119,1674⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg539 : Path ⟨1556401,1866596,1989174,1989210,1989176,1866601,1989176,11119,1674⟩
    ⟨1559201,1869932,1992726,1992855,1992704,1869923,1992726,11140,1679⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg540 : Path ⟨1559201,1869932,1992726,1992855,1992704,1869923,1992726,11140,1679⟩
    ⟨1562001,1873282,1996338,1996390,1996337,1873289,1996337,11158,1683⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg541 : Path ⟨1562001,1873282,1996338,1996390,1996337,1873289,1996337,11158,1683⟩
    ⟨1564801,1876618,1999932,1999955,1999942,1876622,1999942,11180,1685⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg542 : Path ⟨1564801,1876618,1999932,1999955,1999942,1876622,1999942,11180,1685⟩
    ⟨1567601,1879952,2003523,2003575,2003547,1879933,2003523,11193,1686⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg543 : Path ⟨1567601,1879952,2003523,2003575,2003547,1879933,2003523,11193,1686⟩
    ⟨1570401,1883254,2007168,2007165,2007159,1883299,2007168,11203,1686⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg544 : Path ⟨1570401,1883254,2007168,2007165,2007159,1883299,2007168,11203,1686⟩
    ⟨1573201,1886656,2010729,2010740,2010722,1886599,2010722,11222,1687⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg545 : Path ⟨1573201,1886656,2010729,2010740,2010722,1886599,2010722,11222,1687⟩
    ⟨1576001,1890038,2014269,2014330,2014243,1889987,2014269,11247,1690⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg546 : Path ⟨1576001,1890038,2014269,2014330,2014243,1889987,2014269,11247,1690⟩
    ⟨1578801,1893464,2017827,2017855,2017799,1893463,2017827,11267,1692⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg547 : Path ⟨1578801,1893464,2017827,2017855,2017799,1893463,2017827,11267,1692⟩
    ⟨1581601,1896772,2021424,2021460,2021411,1896796,1896796,11286,1697⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg548 : Path ⟨1581601,1896772,2021424,2021460,2021411,1896796,1896796,11286,1697⟩
    ⟨1584401,1900064,2025024,2025065,2025037,1900019,2025024,11309,1701⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg549 : Path ⟨1584401,1900064,2025024,2025065,2025037,1900019,2025024,11309,1701⟩
    ⟨1587201,1903334,2028639,2028700,2028649,1903187,2028639,11330,1702⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg550 : Path ⟨1587201,1903334,2028639,2028700,2028649,1903187,2028639,11330,1702⟩
    ⟨1590001,1906726,2032227,2032245,2032226,1906696,2032226,11343,1704⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg551 : Path ⟨1590001,1906726,2032227,2032245,2032226,1906696,2032226,11343,1704⟩
    ⟨1592801,1910066,2035818,2035875,2035768,1910051,2035818,11358,1707⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg552 : Path ⟨1592801,1910066,2035818,2035875,2035768,1910051,2035818,11358,1707⟩
    ⟨1595601,1913434,2039388,2039415,2039394,1913461,1913461,11380,1709⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg553 : Path ⟨1595601,1913434,2039388,2039415,2039394,1913461,1913461,11380,1709⟩
    ⟨1598401,1916848,2042937,2042985,2042936,1916717,2042936,11401,1711⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg554 : Path ⟨1598401,1916848,2042937,2042985,2042936,1916717,2042936,11401,1711⟩
    ⟨1601201,1920178,2046519,2046565,2046513,1920127,2046519,11425,1714⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg555 : Path ⟨1601201,1920178,2046519,2046565,2046513,1920127,2046519,11425,1714⟩
    ⟨1604001,1923538,2050089,2050160,2050062,1923449,2050089,11448,1718⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg556 : Path ⟨1604001,1923538,2050089,2050160,2050062,1923449,2050089,11448,1718⟩
    ⟨1606801,1926884,2053671,2053735,2053674,1926881,2053674,11466,1723⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg557 : Path ⟨1606801,1926884,2053671,2053735,2053674,1926881,2053674,11466,1723⟩
    ⟨1609601,1930288,2057253,2057265,2057244,1930291,2057253,11485,1728⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg558 : Path ⟨1609601,1930288,2057253,2057265,2057244,1930291,2057253,11485,1728⟩
    ⟨1612401,1933678,2060829,2060840,2060807,1933657,2060829,11500,1728⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg559 : Path ⟨1612401,1933678,2060829,2060840,2060807,1933657,2060829,11500,1728⟩
    ⟨1615201,1937074,2064366,2064420,2064384,1937078,2064384,11520,1731⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg560 : Path ⟨1615201,1937074,2064366,2064420,2064384,1937078,2064384,11520,1731⟩
    ⟨1618001,1940338,2068002,2068035,2068003,1940257,2068002,11538,1731⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg561 : Path ⟨1618001,1940338,2068002,2068035,2068003,1940257,2068002,11538,1731⟩
    ⟨1620801,1943642,2071596,2071640,2071629,1943623,2071629,11557,1734⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg562 : Path ⟨1620801,1943642,2071596,2071640,2071629,1943623,2071629,11557,1734⟩
    ⟨1623601,1947034,2075172,2075200,2075171,1946989,2075171,11578,1738⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg563 : Path ⟨1623601,1947034,2075172,2075200,2075171,1946989,2075171,11578,1738⟩
    ⟨1626401,1950314,2078781,2078785,2078790,1950311,2078781,11604,1741⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg564 : Path ⟨1626401,1950314,2078781,2078785,2078790,1950311,2078781,11604,1741⟩
    ⟨1629201,1953704,2082351,2082375,2082353,1953688,2082351,11619,1742⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg565 : Path ⟨1629201,1953704,2082351,2082375,2082353,1953688,2082351,11619,1742⟩
    ⟨1632001,1957058,2085894,2086020,2085902,1956977,2085902,11639,1742⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg566 : Path ⟨1632001,1957058,2085894,2086020,2085902,1956977,2085902,11639,1742⟩
    ⟨1634801,1960352,2089533,2089555,2089528,1960354,2089533,11662,1747⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg567 : Path ⟨1634801,1960352,2089533,2089555,2089528,1960354,2089533,11662,1747⟩
    ⟨1637601,1963798,2093091,2093100,2093077,1963786,2093091,11675,1751⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg568 : Path ⟨1637601,1963798,2093091,2093100,2093077,1963786,2093091,11675,1751⟩
    ⟨1640401,1967134,2096664,2096715,2096654,1967108,2096654,11695,1754⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg569 : Path ⟨1640401,1967134,2096664,2096715,2096654,1967108,2096654,11695,1754⟩
    ⟨1643201,1970468,2100246,2100300,2100259,1970441,2100259,11716,1758⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg570 : Path ⟨1643201,1970468,2100246,2100300,2100259,1970441,2100259,11716,1758⟩
    ⟨1646001,1973822,2103846,2103880,2103836,1973807,2103836,11733,1760⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg571 : Path ⟨1646001,1973822,2103846,2103880,2103836,1973807,2103836,11733,1760⟩
    ⟨1648801,1977236,2107407,2107430,2107406,1977272,2107406,11746,1764⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg572 : Path ⟨1648801,1977236,2107407,2107430,2107406,1977272,2107406,11746,1764⟩
    ⟨1651601,1980544,2111034,2111035,2111032,1980407,2111034,11762,1764⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg573 : Path ⟨1651601,1980544,2111034,2111035,2111032,1980407,2111034,11762,1764⟩
    ⟨1654401,1983878,2114583,2114680,2114588,1983817,2114588,11783,1769⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg574 : Path ⟨1654401,1983878,2114583,2114680,2114588,1983817,2114588,11783,1769⟩
    ⟨1657201,1987226,2118192,2118240,2118207,1987238,2118207,11796,1771⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg575 : Path ⟨1657201,1987226,2118192,2118240,2118207,1987238,2118207,11796,1771⟩
    ⟨1660001,1990558,2121792,2121835,2121798,1990483,2121792,11813,1774⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg576 : Path ⟨1660001,1990558,2121792,2121835,2121798,1990483,2121792,11813,1774⟩
    ⟨1662801,1993898,2125356,2125460,2125354,1993871,2125354,11834,1777⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg577 : Path ⟨1662801,1993898,2125356,2125460,2125354,1993871,2125354,11834,1777⟩
    ⟨1665601,1997224,2128956,2129060,2128952,1997182,2128952,11852,1779⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg578 : Path ⟨1665601,1997224,2128956,2129060,2128952,1997182,2128952,11852,1779⟩
    ⟨1668401,2000566,2132544,2132640,2132557,2000471,2132544,11871,1783⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg579 : Path ⟨1668401,2000566,2132544,2132640,2132557,2000471,2132544,11871,1783⟩
    ⟨1671201,2003864,2136129,2136250,2136162,2003914,2136162,11892,1785⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg580 : Path ⟨1671201,2003864,2136129,2136250,2136162,2003914,2136162,11892,1785⟩
    ⟨1674001,2007232,2139744,2139810,2139704,2007247,2139704,11908,1787⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg581 : Path ⟨1674001,2007232,2139744,2139810,2139704,2007247,2139704,11908,1787⟩
    ⟨1676801,2010632,2143317,2143325,2143309,2010646,2143317,11929,1793⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg582 : Path ⟨1676801,2010632,2143317,2143325,2143309,2010646,2143317,11929,1793⟩
    ⟨1679601,2013982,2146911,2146910,2146907,2013913,2146911,11948,1797⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg583 : Path ⟨1679601,2013982,2146911,2146910,2146907,2013913,2146911,11948,1797⟩
    ⟨1682401,2017402,2150451,2150475,2150428,2017433,2150428,11966,1801⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg584 : Path ⟨1682401,2017402,2150451,2150475,2150428,2017433,2150428,11966,1801⟩
    ⟨1685201,2020868,2153949,2154055,2153914,2020898,2153949,11988,1806⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg585 : Path ⟨1685201,2020868,2153949,2154055,2153914,2020898,2153949,11988,1806⟩
    ⟨1688001,2024306,2157507,2157590,2157519,2024297,2157519,12002,1807⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg586 : Path ⟨1688001,2024306,2157507,2157590,2157519,2024297,2157519,12002,1807⟩
    ⟨1690801,2027714,2161101,2161120,2161082,2027443,2161082,12022,1809⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg587 : Path ⟨1690801,2027714,2161101,2161120,2161082,2027443,2161082,12022,1809⟩
    ⟨1693601,2031026,2164692,2164715,2164687,2031007,2164692,12039,1810⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg588 : Path ⟨1693601,2031026,2164692,2164715,2164687,2031007,2164692,12039,1810⟩
    ⟨1696401,2034352,2168283,2168345,2168278,2034307,2168283,12054,1813⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg589 : Path ⟨1696401,2034352,2168283,2168345,2168278,2034307,2168283,12054,1813⟩
    ⟨1699201,2037724,2171862,2171910,2171876,2037739,2171876,12068,1815⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg590 : Path ⟨1699201,2037724,2171862,2171910,2171876,2037739,2171876,12068,1815⟩
    ⟨1702001,2041048,2175471,2175515,2175446,2041061,2175471,12086,1822⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg591 : Path ⟨1702001,2041048,2175471,2175515,2175446,2041061,2175471,12086,1822⟩
    ⟨1704801,2044388,2179062,2179085,2179058,2044339,2179062,12107,1824⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg592 : Path ⟨1704801,2044388,2179062,2179085,2179058,2044339,2179062,12107,1824⟩
    ⟨1707601,2047702,2182644,2182660,2182649,2047694,2182649,12137,1828⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg593 : Path ⟨1707601,2047702,2182644,2182660,2182649,2047694,2182649,12137,1828⟩
    ⟨1710401,2051152,2186187,2186190,2186191,2051137,2186187,12155,1829⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg594 : Path ⟨1710401,2051152,2186187,2186190,2186191,2051137,2186187,12155,1829⟩
    ⟨1713201,2054498,2189751,2189810,2189726,2054536,2189726,12175,1831⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg595 : Path ⟨1713201,2054498,2189751,2189810,2189726,2054536,2189726,12175,1831⟩
    ⟨1716001,2057878,2193321,2193370,2193324,2057891,2193324,12195,1835⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg596 : Path ⟨1716001,2057878,2193321,2193370,2193324,2057891,2193324,12195,1835⟩
    ⟨1718801,2061224,2196918,2196915,2196908,2061169,2196918,12222,1838⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg597 : Path ⟨1718801,2061224,2196918,2196915,2196908,2061169,2196918,12222,1838⟩
    ⟨1721601,2064556,2200506,2200540,2200492,2064491,1,12236,1839⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg598 : Path ⟨1721601,2064556,2200506,2200540,2200492,2064491,1,12236,1839⟩
    ⟨1724401,2067874,2204064,2204185,2204097,2067791,2204097,12254,1843⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg599 : Path ⟨1724401,2067874,2204064,2204185,2204097,2067791,2204097,12254,1843⟩
    ⟨1727201,2071226,2207661,2207770,2207653,2071091,2207661,12275,1849⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg600 : Path ⟨1727201,2071226,2207661,2207770,2207653,2071091,2207661,12275,1849⟩
    ⟨1730001,2074538,2211291,2211335,2211293,2074556,2211293,12287,1849⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg601 : Path ⟨1730001,2074538,2211291,2211335,2211293,2074556,2211293,12287,1849⟩
    ⟨1732801,2077888,2214864,2214920,2214877,2077867,2214877,12309,1851⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg602 : Path ⟨1732801,2077888,2214864,2214920,2214877,2077867,2214877,12309,1851⟩
    ⟨1735601,2081194,2218494,2218500,2218496,2081167,2218494,12324,1853⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg603 : Path ⟨1735601,2081194,2218494,2218500,2218496,2081167,2218494,12324,1853⟩
    ⟨1738401,2084542,2222091,2222090,2222087,2084489,2222091,12341,1855⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg604 : Path ⟨1738401,2084542,2222091,2222090,2222087,2084489,2222091,12341,1855⟩
    ⟨1741201,2087882,2225658,2225675,2225671,2087888,2225671,12366,1856⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg605 : Path ⟨1741201,2087882,2225658,2225675,2225671,2087888,2225671,12366,1856⟩
    ⟨1744001,2091286,2229201,2229245,2229199,2091188,2229201,12392,1861⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg606 : Path ⟨1744001,2091286,2229201,2229245,2229199,2091188,2229201,12392,1861⟩
    ⟨1746801,2094622,2232771,2232850,2232783,2094664,2232783,12410,1864⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg607 : Path ⟨1746801,2094622,2232771,2232850,2232783,2094664,2232783,12410,1864⟩
    ⟨1749601,2097952,2236362,2236440,2236346,2097931,2236346,12434,1868⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg608 : Path ⟨1749601,2097952,2236362,2236440,2236346,2097931,2236346,12434,1868⟩
    ⟨1752401,2101252,2239977,2240020,2239979,2101264,2239977,12454,1870⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg609 : Path ⟨1752401,2101252,2239977,2240020,2239979,2101264,2239977,12454,1870⟩
    ⟨1755201,2104636,2243532,2243615,2243521,2104652,2243532,12473,1872⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg610 : Path ⟨1755201,2104636,2243532,2243615,2243521,2104652,2243532,12473,1872⟩
    ⟨1758001,2108002,2247108,2247175,2247091,2108018,2108018,12497,1873⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg611 : Path ⟨1758001,2108002,2247108,2247175,2247091,2108018,2108018,12497,1873⟩
    ⟨1760801,2111356,2250696,2250745,2250689,2111329,2250696,12516,1875⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg612 : Path ⟨1760801,2111356,2250696,2250745,2250689,2111329,2250696,12516,1875⟩
    ⟨1763601,2114698,2254272,2254330,2254252,2114761,2254252,12539,1876⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg613 : Path ⟨1763601,2114698,2254272,2254330,2254252,2114761,2254252,12539,1876⟩
    ⟨1766401,2118016,2257836,2257970,2257843,2117984,2257843,12561,1879⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg614 : Path ⟨1766401,2118016,2257836,2257970,2257843,2117984,2257843,12561,1879⟩
    ⟨1769201,2121454,2261427,2261445,2261413,2121416,2261427,12579,1882⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg615 : Path ⟨1769201,2121454,2261427,2261445,2261413,2121416,2261427,12579,1882⟩
    ⟨1772001,2124796,2265009,2265040,2265011,2124793,2265011,12597,1885⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg616 : Path ⟨1772001,2124796,2265009,2265040,2265011,2124793,2265011,12597,1885⟩
    ⟨1774801,2128208,2268561,2268595,2268588,2128181,2268588,12614,1888⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg617 : Path ⟨1774801,2128208,2268561,2268595,2268588,2128181,2268588,12614,1888⟩
    ⟨1777601,2131576,2272113,2272230,2272102,2131547,2272113,12635,1892⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg618 : Path ⟨1777601,2131576,2272113,2272230,2272102,2131547,2272113,12635,1892⟩
    ⟨1780401,2134886,2275716,2275855,2275707,2134847,2275716,12650,1894⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg619 : Path ⟨1780401,2134886,2275716,2275855,2275707,2134847,2275716,12650,1894⟩
    ⟨1783201,2138272,2279313,2279375,2279326,2138257,2279326,12666,1898⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg620 : Path ⟨1783201,2138272,2279313,2279375,2279326,2138257,2279326,12666,1898⟩
    ⟨1786001,2141626,2282883,2282955,2282903,2141491,2282883,12691,1901⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg621 : Path ⟨1786001,2141626,2282883,2282955,2282903,2141491,2282883,12691,1901⟩
    ⟨1788801,2144972,2286501,2286500,2286487,2144879,2286501,12709,1902⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg622 : Path ⟨1788801,2144972,2286501,2286500,2286487,2144879,2286501,12709,1902⟩
    ⟨1791601,2148326,2290068,2290105,2290064,2148289,2290064,12727,1904⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg623 : Path ⟨1791601,2148326,2290068,2290105,2290064,2148289,2290064,12727,1904⟩
    ⟨1794401,2151752,2293608,2293665,2293606,2151644,2293608,12749,1912⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg624 : Path ⟨1794401,2151752,2293608,2293665,2293606,2151644,2293608,12749,1912⟩
    ⟨1797201,2155168,2297142,2297195,2297141,2155021,2297142,12778,1916⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg625 : Path ⟨1797201,2155168,2297142,2297195,2297141,2155021,2297142,12778,1916⟩
    ⟨1800001,2158544,2300721,2300775,2300732,2158442,2300732,12793,1916⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg626 : Path ⟨1800001,2158544,2300721,2300775,2300732,2158442,2300732,12793,1916⟩
    ⟨1802801,2161828,2304348,2304350,2304337,2161709,2304348,12817,1920⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg627 : Path ⟨1802801,2161828,2304348,2304350,2304337,2161709,2304348,12817,1920⟩
    ⟨1805601,2165132,2307933,2307950,2307942,2165141,2307942,12840,1926⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg628 : Path ⟨1805601,2165132,2307933,2307950,2307942,2165141,2307942,12840,1926⟩
    ⟨1808401,2168494,2311521,2311525,2311519,2168441,2311519,12859,1928⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg629 : Path ⟨1808401,2168494,2311521,2311525,2311519,2168441,2311519,12859,1928⟩
    ⟨1811201,2171852,2315064,2315135,2315089,2171807,2315064,12882,1930⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg630 : Path ⟨1811201,2171852,2315064,2315135,2315089,2171807,2315064,12882,1930⟩
    ⟨1814001,2175242,2318661,2318660,2318638,2175239,2318638,12902,1931⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg631 : Path ⟨1814001,2175242,2318661,2318660,2318638,2175239,2318638,12902,1931⟩
    ⟨1816801,2178584,2322219,2322280,2322229,2178583,2322229,12921,1933⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg632 : Path ⟨1816801,2178584,2322219,2322280,2322229,2178583,2322229,12921,1933⟩
    ⟨1819601,2181958,2325816,2325825,2325813,2181839,2325816,12942,1935⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg633 : Path ⟨1819601,2181958,2325816,2325825,2325813,2181839,2325816,12942,1935⟩
    ⟨1822401,2185318,2329386,2329420,2329376,2185271,2329376,12960,1941⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg634 : Path ⟨1822401,2185318,2329386,2329420,2329376,2185271,2329376,12960,1941⟩
    ⟨1825201,2188654,2332968,2333000,2332974,2188483,2332974,12985,1944⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg635 : Path ⟨1825201,2188654,2332968,2333000,2332974,2188483,2332974,12985,1944⟩
    ⟨1828001,2191982,2336544,2336610,2336551,2192003,2336551,13003,1947⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg636 : Path ⟨1828001,2191982,2336544,2336610,2336551,2192003,2336551,13003,1947⟩
    ⟨1830801,2195336,2340126,2340210,2340121,2195314,2340126,13021,1949⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg637 : Path ⟨1830801,2195336,2340126,2340210,2340121,2195314,2340126,13021,1949⟩
    ⟨1833601,2198722,2343696,2343750,2343698,2198702,2343698,13045,1953⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg638 : Path ⟨1833601,2198722,2343696,2343750,2343698,2198702,2343698,13045,1953⟩
    ⟨1836401,2202086,2347284,2347295,2347289,2202068,2347284,13066,1956⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg639 : Path ⟨1836401,2202086,2347284,2347295,2347289,2202068,2347284,13066,1956⟩
    ⟨1839201,2205416,2350866,2350910,2350852,2205379,1,13087,1957⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg640 : Path ⟨1839201,2205416,2350866,2350910,2350852,2205379,1,13087,1957⟩
    ⟨1842001,2208758,2354448,2354490,2354471,2208679,2354471,13105,1959⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg641 : Path ⟨1842001,2208758,2354448,2354490,2354471,2208679,2354471,13105,1959⟩
    ⟨1844801,2212108,2358054,2358060,2358062,2212034,2358054,13122,1959⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg642 : Path ⟨1844801,2212108,2358054,2358060,2358062,2212034,2358054,13122,1959⟩
    ⟨1847601,2215594,2361564,2361615,2361569,2215609,2361564,13135,1960⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg643 : Path ⟨1847601,2215594,2361564,2361615,2361569,2215609,2361564,13135,1960⟩
    ⟨1850401,2219032,2365119,2365160,2365111,2218931,2365111,13155,1964⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg644 : Path ⟨1850401,2219032,2365119,2365160,2365111,2218931,2365111,13155,1964⟩
    ⟨1853201,2222392,2368698,2368720,2368702,2222363,2368698,13176,1966⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg645 : Path ⟨1853201,2222392,2368698,2368720,2368702,2222363,2368698,13176,1966⟩
    ⟨1856001,2225686,2372301,2372320,2372314,2225663,2372314,13197,1968⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg646 : Path ⟨1856001,2225686,2372301,2372320,2372314,2225663,2372314,13197,1968⟩
    ⟨1858801,2229032,2375883,2375930,2375884,2228963,2375884,13215,1970⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg647 : Path ⟨1858801,2229032,2375883,2375930,2375884,2228963,2375884,13215,1970⟩
    ⟨1861601,2232404,2379471,2379485,2379468,2232373,2379471,13233,1974⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg648 : Path ⟨1861601,2232404,2379471,2379485,2379468,2232373,2379471,13233,1974⟩
    ⟨1864401,2235736,2383068,2383065,2383059,2235728,2383068,13255,1978⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg649 : Path ⟨1864401,2235736,2383068,2383065,2383059,2235728,2383068,13255,1978⟩
    ⟨1867201,2239096,2386632,2386645,2386636,2239072,2386636,13276,1982⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg650 : Path ⟨1867201,2239096,2386632,2386645,2386636,2239072,2386636,13276,1982⟩
    ⟨1870001,2242448,2390229,2390230,2390206,2242339,2390229,13295,1985⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg651 : Path ⟨1870001,2242448,2390229,2390230,2390206,2242339,2390229,13295,1985⟩
    ⟨1872801,2245736,2393802,2393880,2393783,2245727,2393802,13317,1987⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg652 : Path ⟨1872801,2245736,2393802,2393880,2393783,2245727,2393802,13317,1987⟩
    ⟨1875601,2249092,2397399,2397425,2397416,2249038,2397416,13336,1990⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg653 : Path ⟨1875601,2249092,2397399,2397425,2397416,2249038,2397416,13336,1990⟩
    ⟨1878401,2252468,2400966,2401005,2400958,2252437,2400966,13356,1992⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg654 : Path ⟨1878401,2252468,2400966,2401005,2400958,2252437,2400966,13356,1992⟩
    ⟨1881201,2255842,2404554,2404555,2404556,2255737,2404554,13376,1999⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg655 : Path ⟨1881201,2255842,2404554,2404555,2404556,2255737,2404554,13376,1999⟩
    ⟨1884001,2259206,2408106,2408170,2408112,2259169,2408112,13395,2000⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg656 : Path ⟨1884001,2259206,2408106,2408170,2408112,2259169,2408112,13395,2000⟩
    ⟨1886801,2262488,2411721,2411775,2411717,2262436,2411721,13417,2002⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg657 : Path ⟨1886801,2262488,2411721,2411775,2411717,2262436,2411721,13417,2002⟩
    ⟨1889601,2265826,2415324,2415330,2415322,2265769,2415324,13438,2006⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg658 : Path ⟨1889601,2265826,2415324,2415330,2415322,2265769,2415324,13438,2006⟩
    ⟨1892401,2269304,2418834,2418840,2418829,2269289,2418829,13465,2008⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg659 : Path ⟨1892401,2269304,2418834,2418840,2418829,2269289,2418829,13465,2008⟩
    ⟨1895201,2272594,2422416,2422495,2422413,2272567,2422416,13486,2012⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg660 : Path ⟨1895201,2272594,2422416,2422495,2422413,2272567,2422416,13486,2012⟩
    ⟨1898001,2275928,2426001,2426060,2425969,2275999,2426001,13511,2013⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg661 : Path ⟨1898001,2275928,2426001,2426060,2425969,2275999,2426001,13511,2013⟩
    ⟨1900801,2279264,2429613,2429640,2429602,2279266,2429602,13526,2015⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg662 : Path ⟨1900801,2279264,2429613,2429640,2429602,2279266,2429602,13526,2015⟩
    ⟨1903601,2282642,2433192,2433210,2433193,2282599,2433193,13541,2016⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg663 : Path ⟨1903601,2282642,2433192,2433210,2433193,2282599,2433193,13541,2016⟩
    ⟨1906401,2285926,2436807,2436835,2436819,2285932,2436819,13556,2019⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg664 : Path ⟨1906401,2285926,2436807,2436835,2436819,2285932,2436819,13556,2019⟩
    ⟨1909201,2289232,2440422,2440450,2440403,2289199,2440403,13574,2021⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg665 : Path ⟨1909201,2289232,2440422,2440450,2440403,2289199,2440403,13574,2021⟩
    ⟨1912001,2292566,2443992,2444055,2444001,2292499,2443992,13595,2022⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg666 : Path ⟨1912001,2292566,2443992,2444055,2444001,2292499,2443992,13595,2022⟩
    ⟨1914801,2295922,2447574,2447620,2447578,2295821,2447578,13619,2025⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg667 : Path ⟨1914801,2295922,2447574,2447620,2447578,2295821,2447578,13619,2025⟩
    ⟨1917601,2299306,2451102,2451220,2451106,2299319,2451106,13643,2027⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg668 : Path ⟨1917601,2299306,2451102,2451220,2451106,2299319,2451106,13643,2027⟩
    ⟨1920401,2302634,2454729,2454765,2454753,2302487,2454729,13661,2030⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg669 : Path ⟨1920401,2302634,2454729,2454765,2454753,2302487,2454729,13661,2030⟩
    ⟨1923201,2305946,2458308,2458370,2458316,2305952,2458316,13686,2031⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg670 : Path ⟨1923201,2305946,2458308,2458370,2458316,2305952,2458316,13686,2031⟩
    ⟨1926001,2309302,2461911,2461930,2461914,2309219,2461914,13705,2033⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg671 : Path ⟨1926001,2309302,2461911,2461930,2461914,2309219,2461914,13705,2033⟩
    ⟨1928801,2312678,2465487,2465490,2465491,2312651,2465487,13723,2035⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg672 : Path ⟨1928801,2312678,2465487,2465490,2465491,2312651,2465487,13723,2035⟩
    ⟨1931601,2316052,2469051,2469100,2469061,2316017,2469061,13738,2038⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg673 : Path ⟨1931601,2316052,2469051,2469100,2469061,2316017,2469061,13738,2038⟩
    ⟨1934401,2319458,2472618,2472635,2472631,2319427,2472631,13758,2041⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg674 : Path ⟨1934401,2319458,2472618,2472635,2472631,2319427,2472631,13758,2041⟩
    ⟨1937201,2322874,2476167,2476190,2476159,2322892,2476167,13779,2041⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg675 : Path ⟨1937201,2322874,2476167,2476190,2476159,2322892,2476167,13779,2041⟩
    ⟨1940001,2326264,2479731,2479770,2479729,2326313,2479731,13795,2045⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg676 : Path ⟨1940001,2326264,2479731,2479770,2479729,2326313,2479731,13795,2045⟩
    ⟨1942801,2329664,2483298,2483335,2483264,2329657,2483264,13815,2048⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg677 : Path ⟨1942801,2329664,2483298,2483335,2483264,2329657,2483264,13815,2048⟩
    ⟨1945601,2333026,2486853,2486945,2486862,2332979,2486853,13832,2049⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg678 : Path ⟨1945601,2333026,2486853,2486945,2486862,2332979,2486853,13832,2049⟩
    ⟨1948401,2336282,2490447,2490600,2490453,2336312,2490453,13856,2052⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg679 : Path ⟨1948401,2336282,2490447,2490600,2490453,2336312,2490453,13856,2052⟩
    ⟨1951201,2339566,2494056,2494235,2494058,2339447,2494058,13877,2056⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg680 : Path ⟨1951201,2339566,2494056,2494235,2494058,2339447,2494058,13877,2056⟩
    ⟨1954001,2342948,2497644,2497745,2497649,2342923,2497644,13898,2058⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg681 : Path ⟨1954001,2342948,2497644,2497745,2497649,2342923,2497644,13898,2058⟩
    ⟨1956801,2346334,2501214,2501310,2501198,2346377,2501214,13918,2060⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg682 : Path ⟨1956801,2346334,2501214,2501310,2501198,2346377,2501214,13918,2060⟩
    ⟨1959601,2349674,2504832,2504865,2504838,2349611,2504838,13933,2061⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg683 : Path ⟨1959601,2349674,2504832,2504865,2504838,2349611,2504838,13933,2061⟩
    ⟨1962401,2352986,2508441,2508455,2508436,2352988,2508441,13953,2062⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg684 : Path ⟨1962401,2352986,2508441,2508455,2508436,2352988,2508441,13953,2062⟩
    ⟨1965201,2356282,2512029,2512085,2512041,2356288,2512029,13973,2064⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg685 : Path ⟨1965201,2356282,2512029,2512085,2512041,2356288,2512029,13973,2064⟩
    ⟨1968001,2359622,2515608,2515675,2515597,2359621,2515597,13999,2071⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg686 : Path ⟨1968001,2359622,2515608,2515675,2515597,2359621,2515597,13999,2071⟩
    ⟨1970801,2362984,2519196,2519205,2519174,2362943,2519196,14024,2077⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg687 : Path ⟨1970801,2362984,2519196,2519205,2519174,2362943,2519196,14024,2077⟩
    ⟨1973601,2366326,2522769,2522820,2522772,2366353,2366353,14038,2080⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg688 : Path ⟨1973601,2366326,2522769,2522820,2522772,2366353,2366353,14038,2080⟩
    ⟨1976401,2369704,2526351,2526410,2526328,2369708,2526328,14054,2083⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg689 : Path ⟨1976401,2369704,2526351,2526410,2526328,2369708,2526328,14054,2083⟩
    ⟨1979201,2373002,2529972,2530005,2529968,2372953,2529972,14070,2086⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg690 : Path ⟨1979201,2373002,2529972,2530005,2529968,2372953,2529972,14070,2086⟩
    ⟨1982001,2376364,2533563,2533565,2533552,2376407,2533563,14088,2090⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg691 : Path ⟨1982001,2376364,2533563,2533565,2533552,2376407,2533563,14088,2090⟩
    ⟨1984801,2379772,2537082,2537160,2537094,2379751,2537094,14112,2091⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg692 : Path ⟨1984801,2379772,2537082,2537160,2537094,2379751,2537094,14112,2091⟩
    ⟨1987601,2383142,2540676,2540705,2540671,2383051,2540676,14135,2095⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg693 : Path ⟨1987601,2383142,2540676,2540705,2540671,2383051,2540676,14135,2095⟩
    ⟨1990401,2386414,2544264,2544365,2544276,2386373,2544264,14152,2097⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg694 : Path ⟨1990401,2386414,2544264,2544365,2544276,2386373,2544264,14152,2097⟩
    ⟨1993201,2389712,2547891,2547925,2547916,2389607,2547916,14176,2101⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg695 : Path ⟨1993201,2389712,2547891,2547925,2547916,2389607,2547916,14176,2101⟩
    ⟨1996001,2393144,2551464,2551465,2551444,2393039,2551464,14189,2102⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg696 : Path ⟨1996001,2393144,2551464,2551465,2551444,2393039,2551464,14189,2102⟩
    ⟨1998801,2396558,2555019,2555015,2555021,2396537,2555021,14207,2103⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg697 : Path ⟨1998801,2396558,2555019,2555015,2555021,2396537,2555021,14207,2103⟩
    ⟨2001601,2399996,2558541,2558590,2558542,2400002,2558542,14226,2109⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg698 : Path ⟨2001601,2399996,2558541,2558590,2558542,2400002,2558542,14226,2109⟩
    ⟨2004401,2403362,2562126,2562150,2562112,2403313,2562112,14248,2110⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg699 : Path ⟨2004401,2403362,2562126,2562150,2562112,2403313,2562112,14248,2110⟩
    ⟨2007201,2406742,2565702,2565700,2565682,2406767,2565682,14268,2114⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg700 : Path ⟨2007201,2406742,2565702,2565700,2565682,2406767,2565682,14268,2114⟩
    ⟨2010001,2410042,2569278,2569320,2569301,2409979,2569301,14293,2117⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg701 : Path ⟨2010001,2410042,2569278,2569320,2569301,2409979,2569301,14293,2117⟩
    ⟨2012801,2413438,2572848,2572865,2572857,2413444,2572848,14314,2122⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg702 : Path ⟨2012801,2413438,2572848,2572865,2572857,2413444,2572848,14314,2122⟩
    ⟨2015601,2416744,2576436,2576480,2576469,2416711,2576469,14334,2127⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg703 : Path ⟨2015601,2416744,2576436,2576480,2576469,2416711,2576469,14334,2127⟩
    ⟨2018401,2420108,2580018,2580045,2580011,2420066,2580011,14360,2134⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg704 : Path ⟨2018401,2420108,2580018,2580045,2580011,2420066,2580011,14360,2134⟩
    ⟨2021201,2423426,2583621,2583625,2583623,2423399,2583621,14379,2135⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg705 : Path ⟨2021201,2423426,2583621,2583625,2583623,2423399,2583621,14379,2135⟩
    ⟨2024001,2426794,2587173,2587220,2587186,2426831,2587186,14399,2137⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg706 : Path ⟨2024001,2426794,2587173,2587220,2587186,2426831,2587186,14399,2137⟩
    ⟨2026801,2430214,2590749,2590760,2590742,2430241,2590742,14415,2138⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg707 : Path ⟨2026801,2430214,2590749,2590760,2590742,2430241,2590742,14415,2138⟩
    ⟨2029601,2433496,2594373,2594375,2594347,2433497,2594373,14434,2139⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg708 : Path ⟨2029601,2433496,2594373,2594375,2594347,2433497,2594373,14434,2139⟩
    ⟨2032401,2436902,2597922,2597945,2597924,2436841,2597922,14452,2143⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg709 : Path ⟨2032401,2436902,2597922,2597945,2597924,2436841,2597922,14452,2143⟩
    ⟨2035201,2440184,2601528,2601565,2601494,2440229,2601494,14472,2146⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg710 : Path ⟨2035201,2440184,2601528,2601565,2601494,2440229,2601494,14472,2146⟩
    ⟨2038001,2443618,2605086,2605125,2605078,2443529,2605086,14487,2150⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg711 : Path ⟨2038001,2443618,2605086,2605125,2605078,2443529,2605086,14487,2150⟩
    ⟨2040801,2446982,2608659,2608690,2608669,2446994,2608669,14505,2152⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg712 : Path ⟨2040801,2446982,2608659,2608690,2608669,2446994,2608669,14505,2152⟩
    ⟨2043601,2450342,2612241,2612265,2612218,2450393,2612218,14528,2153⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg713 : Path ⟨2043601,2450342,2612241,2612265,2612218,2450393,2612218,14528,2153⟩
    ⟨2046401,2453734,2615799,2615805,2615795,2453693,2615799,14552,2155⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg714 : Path ⟨2046401,2453734,2615799,2615805,2615795,2453693,2615799,14552,2155⟩
    ⟨2049201,2457034,2619381,2619430,2619379,2457059,2619381,14577,2157⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg715 : Path ⟨2049201,2457034,2619381,2619430,2619379,2457059,2619381,14577,2157⟩
    ⟨2052001,2460464,2622951,2622970,2622914,2460491,2622914,14591,2160⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg716 : Path ⟨2052001,2460464,2622951,2622970,2622914,2460491,2622914,14591,2160⟩
    ⟨2054801,2463772,2626542,2626585,2626554,2463758,2626542,14610,2165⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg717 : Path ⟨2054801,2463772,2626542,2626585,2626554,2463758,2626542,14610,2165⟩
    ⟨2057601,2467142,2630118,2630145,2630117,2467091,2630118,14634,2168⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg718 : Path ⟨2057601,2467142,2630118,2630145,2630117,2467091,2630118,14634,2168⟩
    ⟨2060401,2470474,2633709,2633725,2633722,2470457,2633722,14654,2173⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg719 : Path ⟨2060401,2470474,2633709,2633725,2633722,2470457,2633722,14654,2173⟩
    ⟨2063201,2473906,2637243,2637295,2637229,2473889,2637243,14673,2174⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg720 : Path ⟨2063201,2473906,2637243,2637295,2637229,2473889,2637243,14673,2174⟩
    ⟨2066001,2477254,2640822,2640880,2640827,2477233,2640827,14692,2179⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg721 : Path ⟨2066001,2477254,2640822,2640880,2640827,2477233,2640827,14692,2179⟩
    ⟨2068801,2480648,2644398,2644405,2644404,2480621,2644404,14716,2187⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg722 : Path ⟨2068801,2480648,2644398,2644405,2644404,2480621,2644404,14716,2187⟩
    ⟨2071601,2483942,2647998,2648040,2647988,2483767,2647988,14738,2188⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg723 : Path ⟨2071601,2483942,2647998,2648040,2647988,2483767,2647988,14738,2188⟩
    ⟨2074401,2487302,2651592,2651590,2651537,2487298,2651537,14759,2192⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg724 : Path ⟨2074401,2487302,2651592,2651590,2651537,2487298,2651537,14759,2192⟩
    ⟨2077201,2490626,2655147,2655220,2655156,2490521,2655156,14780,2199⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg725 : Path ⟨2077201,2490626,2655147,2655220,2655156,2490521,2655156,14780,2199⟩
    ⟨2080001,2493872,2658783,2658865,2658782,2493832,2658783,14797,2202⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg726 : Path ⟨2080001,2493872,2658783,2658865,2658782,2493832,2658783,14797,2202⟩
    ⟨2082801,2497144,2662407,2662455,2662443,2497099,2662443,14815,2205⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg727 : Path ⟨2082801,2497144,2662407,2662455,2662443,2497099,2662443,14815,2205⟩
    ⟨2085601,2500546,2665977,2666030,2665964,2500531,2665964,14832,2206⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg728 : Path ⟨2085601,2500546,2665977,2666030,2665964,2500531,2665964,14832,2206⟩
    ⟨2088401,2503846,2669559,2669665,2669576,2503787,2669559,14852,2209⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg729 : Path ⟨2088401,2503846,2669559,2669665,2669576,2503787,2669559,14852,2209⟩
    ⟨2091201,2507164,2673189,2673210,2673181,2507131,2673189,14873,2214⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg730 : Path ⟨2091201,2507164,2673189,2673210,2673181,2507131,2673189,14873,2214⟩
    ⟨2094001,2510458,2676816,2676820,2676814,2510387,2676814,14888,2214⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg731 : Path ⟨2094001,2510458,2676816,2676820,2676814,2510387,2676814,14888,2214⟩
    ⟨2096801,2513848,2680362,2680405,2680349,2513753,2680362,14908,2217⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg732 : Path ⟨2096801,2513848,2680362,2680405,2680349,2513753,2680362,14908,2217⟩
    ⟨2099601,2517188,2683938,2684020,2683947,2517218,2683938,14923,2218⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg733 : Path ⟨2099601,2517188,2683938,2684020,2683947,2517218,2683938,14923,2218⟩
    ⟨2102401,2520502,2687541,2687620,2687552,2520551,2687552,14942,2220⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg734 : Path ⟨2102401,2520502,2687541,2687620,2687552,2520551,2687552,14942,2220⟩
    ⟨2105201,2523848,2691159,2691160,2691136,2523719,2691159,14965,2221⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg735 : Path ⟨2105201,2523848,2691159,2691160,2691136,2523719,2691159,14965,2221⟩
    ⟨2108001,2527186,2694732,2694755,2694734,2527129,2694732,14985,2226⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg736 : Path ⟨2108001,2527186,2694732,2694755,2694734,2527129,2694732,14985,2226⟩
    ⟨2110801,2530502,2698314,2698365,2698304,2530517,2698304,15008,2228⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg737 : Path ⟨2110801,2530502,2698314,2698365,2698304,2530517,2698304,15008,2228⟩
    ⟨2113601,2533834,2701917,2701925,2701909,2533751,2701917,15031,2228⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg738 : Path ⟨2113601,2533834,2701917,2701925,2701909,2533751,2701917,15031,2228⟩
    ⟨2116401,2537182,2705484,2705495,2705486,2537194,2705484,15055,2232⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg739 : Path ⟨2116401,2537182,2705484,2705495,2705486,2537194,2705484,15055,2232⟩
    ⟨2119201,2540576,2709048,2709090,2709049,2540527,2709049,15073,2235⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg740 : Path ⟨2119201,2540576,2709048,2709090,2709049,2540527,2709049,15073,2235⟩
    ⟨2122001,2543972,2712624,2712645,2712619,2543948,2712624,15089,2237⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg741 : Path ⟨2122001,2543972,2712624,2712645,2712619,2543948,2712624,15089,2237⟩
    ⟨2124801,2547382,2716158,2716225,2716161,2547413,2716161,15108,2240⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg742 : Path ⟨2124801,2547382,2716158,2716225,2716161,2547413,2716161,15108,2240⟩
    ⟨2127601,2550742,2719746,2719790,2719717,2550713,2719717,15130,2244⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg743 : Path ⟨2127601,2550742,2719746,2719790,2719717,2550713,2719717,15130,2244⟩
    ⟨2130401,2554136,2723307,2723335,2723301,2554079,2723307,15154,2248⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg744 : Path ⟨2130401,2554136,2723307,2723335,2723301,2554079,2723307,15154,2248⟩
    ⟨2133201,2557424,2726901,2726950,2726913,2557412,2726913,15176,2251⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg745 : Path ⟨2133201,2557424,2726901,2726950,2726913,2557412,2726913,15176,2251⟩
    ⟨2136001,2560786,2730468,2730535,2730434,2560723,2730434,15201,2252⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg746 : Path ⟨2136001,2560786,2730468,2730535,2730434,2560723,2730434,15201,2252⟩
    ⟨2138801,2564192,2734017,2734105,2734011,2564188,2734017,15219,2254⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg747 : Path ⟨2138801,2564192,2734017,2734105,2734011,2564188,2734017,15219,2254⟩
    ⟨2141601,2567588,2737599,2737620,2737609,2567587,2737599,15238,2257⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg748 : Path ⟨2141601,2567588,2737599,2737620,2737609,2567587,2737599,15238,2257⟩
    ⟨2144401,2570908,2741196,2741240,2741186,2570821,2741186,15257,2259⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg749 : Path ⟨2144401,2570908,2741196,2741240,2741186,2570821,2741186,15257,2259⟩
    ⟨2147201,2574316,2744751,2744795,2744749,2574253,2744751,15276,2263⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg750 : Path ⟨2147201,2574316,2744751,2744795,2744749,2574253,2744751,15276,2263⟩
    ⟨2150001,2577746,2748306,2748345,2748284,2577773,2748306,15292,2264⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg751 : Path ⟨2150001,2577746,2748306,2748345,2748284,2577773,2748306,15292,2264⟩
    ⟨2152801,2581102,2751891,2751910,2751854,2581073,2751854,15315,2267⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg752 : Path ⟨2152801,2581102,2751891,2751910,2751854,2581073,2751854,15315,2267⟩
    ⟨2155601,2584466,2755446,2755495,2755424,2584373,2755446,15342,2275⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg753 : Path ⟨2155601,2584466,2755446,2755495,2755424,2584373,2755446,15342,2275⟩
    ⟨2158401,2587852,2759016,2759055,2759008,2587838,2759016,15359,2276⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg754 : Path ⟨2158401,2587852,2759016,2759055,2759008,2587838,2759016,15359,2276⟩
    ⟨2161201,2591186,2762598,2762640,2762599,2591149,2762599,15383,2281⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg755 : Path ⟨2161201,2591186,2762598,2762640,2762599,2591149,2762599,15383,2281⟩
    ⟨2164001,2594542,2766192,2766210,2766204,2594537,2766204,15397,2283⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg756 : Path ⟨2164001,2594542,2766192,2766210,2766204,2594537,2766204,15397,2283⟩
    ⟨2166801,2597954,2769756,2769760,2769767,2597881,2769767,15417,2286⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg757 : Path ⟨2166801,2597954,2769756,2769760,2769767,2597881,2769767,15417,2286⟩
    ⟨2169601,2601316,2773314,2773350,2773337,2601269,2773337,15437,2287⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg758 : Path ⟨2169601,2601316,2773314,2773350,2773337,2601269,2773337,15437,2287⟩
    ⟨2172401,2604724,2776887,2776895,2776879,2604701,2776887,15455,2289⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg759 : Path ⟨2172401,2604724,2776887,2776895,2776879,2604701,2776887,15455,2289⟩
    ⟨2175201,2608028,2780496,2780500,2780477,2608001,2780477,15475,2291⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg760 : Path ⟨2175201,2608028,2780496,2780500,2780477,2608001,2780477,15475,2291⟩
    ⟨2178001,2611408,2784042,2784105,2784047,2611411,2784047,15494,2293⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg761 : Path ⟨2178001,2611408,2784042,2784105,2784047,2611411,2784047,15494,2293⟩
    ⟨2180801,2614832,2787579,2787635,2787582,2614799,2787579,15520,2297⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg762 : Path ⟨2180801,2614832,2787579,2787635,2787582,2614799,2787579,15520,2297⟩
    ⟨2183601,2618204,2791128,2791265,2791138,2618143,2791128,15536,2297⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg763 : Path ⟨2183601,2618204,2791128,2791265,2791138,2618143,2791128,15536,2297⟩
    ⟨2186401,2621552,2794728,2794840,2794736,2621564,2794736,15552,2300⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg764 : Path ⟨2186401,2621552,2794728,2794840,2794736,2621564,2794736,15552,2300⟩
    ⟨2189201,2624878,2798352,2798395,2798348,2624831,2798352,15570,2303⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg765 : Path ⟨2189201,2624878,2798352,2798395,2798348,2624831,2798352,15570,2303⟩
    ⟨2192001,2628244,2801937,2801945,2801939,2628197,2801937,15591,2307⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg766 : Path ⟨2192001,2628244,2801937,2801945,2801939,2628197,2801937,15591,2307⟩
    ⟨2194801,2631568,2805516,2805560,2805523,2631563,2805523,15612,2310⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg767 : Path ⟨2194801,2631568,2805516,2805560,2805523,2631563,2805523,15612,2310⟩
    ⟨2197601,2634992,2809056,2809135,2809051,2634962,2809056,15633,2313⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg768 : Path ⟨2197601,2634992,2809056,2809135,2809051,2634962,2809056,15633,2313⟩
    ⟨2200401,2638318,2812641,2812720,2812656,2638207,2812641,15655,2315⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg769 : Path ⟨2200401,2638318,2812641,2812720,2812656,2638207,2812641,15655,2315⟩
    ⟨2203201,2641652,2816241,2816275,2816268,2641628,2816268,15676,2317⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg770 : Path ⟨2203201,2641652,2816241,2816275,2816268,2641628,2816268,15676,2317⟩
    ⟨2206001,2645056,2819784,2819850,2819796,2644939,2819796,15700,2321⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg771 : Path ⟨2206001,2645056,2819784,2819850,2819796,2644939,2819796,15700,2321⟩
    ⟨2208801,2648458,2823372,2823370,2823352,2648536,2823352,15715,2323⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg772 : Path ⟨2208801,2648458,2823372,2823370,2823352,2648536,2823352,15715,2323⟩
    ⟨2211601,2651786,2826939,2826995,2826957,2651792,2826957,15737,2326⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg773 : Path ⟨2211601,2651786,2826939,2826995,2826957,2651792,2826957,15737,2326⟩
    ⟨2214401,2655176,2830518,2830530,2830513,2655103,2830513,15761,2327⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg774 : Path ⟨2214401,2655176,2830518,2830530,2830513,2655103,2830513,15761,2327⟩
    ⟨2217201,2658566,2834058,2834125,2834048,2658568,2834048,15782,2331⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg775 : Path ⟨2217201,2658566,2834058,2834125,2834048,2658568,2834048,15782,2331⟩
    second :=
  part (by decide +kernel) (by decide) (by decide)

theorem first_path : Path first second :=
  (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg1
    (Path.join seg2
    seg3))
    (Path.join seg4
    (Path.join seg5
    seg6)))
    (Path.join (Path.join seg7
    (Path.join seg8
    seg9))
    (Path.join seg10
    (Path.join seg11
    seg12))))
    (Path.join (Path.join (Path.join seg13
    (Path.join seg14
    seg15))
    (Path.join seg16
    (Path.join seg17
    seg18)))
    (Path.join (Path.join seg19
    (Path.join seg20
    seg21))
    (Path.join seg22
    (Path.join seg23
    seg24)))))
    (Path.join (Path.join (Path.join (Path.join seg25
    (Path.join seg26
    seg27))
    (Path.join seg28
    (Path.join seg29
    seg30)))
    (Path.join (Path.join seg31
    (Path.join seg32
    seg33))
    (Path.join seg34
    (Path.join seg35
    seg36))))
    (Path.join (Path.join (Path.join seg37
    (Path.join seg38
    seg39))
    (Path.join seg40
    (Path.join seg41
    seg42)))
    (Path.join (Path.join seg43
    (Path.join seg44
    seg45))
    (Path.join seg46
    (Path.join seg47
    seg48))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg49
    (Path.join seg50
    seg51))
    (Path.join seg52
    (Path.join seg53
    seg54)))
    (Path.join (Path.join seg55
    (Path.join seg56
    seg57))
    (Path.join seg58
    (Path.join seg59
    seg60))))
    (Path.join (Path.join (Path.join seg61
    (Path.join seg62
    seg63))
    (Path.join seg64
    (Path.join seg65
    seg66)))
    (Path.join (Path.join seg67
    (Path.join seg68
    seg69))
    (Path.join seg70
    (Path.join seg71
    seg72)))))
    (Path.join (Path.join (Path.join (Path.join seg73
    (Path.join seg74
    seg75))
    (Path.join seg76
    (Path.join seg77
    seg78)))
    (Path.join (Path.join seg79
    (Path.join seg80
    seg81))
    (Path.join seg82
    (Path.join seg83
    seg84))))
    (Path.join (Path.join (Path.join seg85
    (Path.join seg86
    seg87))
    (Path.join seg88
    (Path.join seg89
    seg90)))
    (Path.join (Path.join seg91
    (Path.join seg92
    seg93))
    (Path.join seg94
    (Path.join seg95
    seg96)))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg97
    (Path.join seg98
    seg99))
    (Path.join seg100
    (Path.join seg101
    seg102)))
    (Path.join (Path.join seg103
    (Path.join seg104
    seg105))
    (Path.join seg106
    (Path.join seg107
    seg108))))
    (Path.join (Path.join (Path.join seg109
    (Path.join seg110
    seg111))
    (Path.join seg112
    (Path.join seg113
    seg114)))
    (Path.join (Path.join seg115
    (Path.join seg116
    seg117))
    (Path.join seg118
    (Path.join seg119
    seg120)))))
    (Path.join (Path.join (Path.join (Path.join seg121
    (Path.join seg122
    seg123))
    (Path.join seg124
    (Path.join seg125
    seg126)))
    (Path.join (Path.join seg127
    (Path.join seg128
    seg129))
    (Path.join seg130
    (Path.join seg131
    seg132))))
    (Path.join (Path.join (Path.join seg133
    (Path.join seg134
    seg135))
    (Path.join seg136
    (Path.join seg137
    seg138)))
    (Path.join (Path.join seg139
    (Path.join seg140
    seg141))
    (Path.join seg142
    (Path.join seg143
    seg144))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg145
    (Path.join seg146
    seg147))
    (Path.join seg148
    (Path.join seg149
    seg150)))
    (Path.join (Path.join seg151
    (Path.join seg152
    seg153))
    (Path.join seg154
    (Path.join seg155
    seg156))))
    (Path.join (Path.join (Path.join seg157
    (Path.join seg158
    seg159))
    (Path.join seg160
    (Path.join seg161
    seg162)))
    (Path.join (Path.join seg163
    (Path.join seg164
    seg165))
    (Path.join seg166
    (Path.join seg167
    seg168)))))
    (Path.join (Path.join (Path.join (Path.join seg169
    (Path.join seg170
    seg171))
    (Path.join seg172
    (Path.join seg173
    seg174)))
    (Path.join (Path.join seg175
    (Path.join seg176
    seg177))
    (Path.join seg178
    (Path.join seg179
    seg180))))
    (Path.join (Path.join (Path.join seg181
    (Path.join seg182
    seg183))
    (Path.join seg184
    (Path.join seg185
    seg186)))
    (Path.join (Path.join seg187
    (Path.join seg188
    seg189))
    (Path.join (Path.join seg190
    seg191)
    (Path.join seg192
    seg193))))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg194
    (Path.join seg195
    seg196))
    (Path.join seg197
    (Path.join seg198
    seg199)))
    (Path.join (Path.join seg200
    (Path.join seg201
    seg202))
    (Path.join seg203
    (Path.join seg204
    seg205))))
    (Path.join (Path.join (Path.join seg206
    (Path.join seg207
    seg208))
    (Path.join seg209
    (Path.join seg210
    seg211)))
    (Path.join (Path.join seg212
    (Path.join seg213
    seg214))
    (Path.join seg215
    (Path.join seg216
    seg217)))))
    (Path.join (Path.join (Path.join (Path.join seg218
    (Path.join seg219
    seg220))
    (Path.join seg221
    (Path.join seg222
    seg223)))
    (Path.join (Path.join seg224
    (Path.join seg225
    seg226))
    (Path.join seg227
    (Path.join seg228
    seg229))))
    (Path.join (Path.join (Path.join seg230
    (Path.join seg231
    seg232))
    (Path.join seg233
    (Path.join seg234
    seg235)))
    (Path.join (Path.join seg236
    (Path.join seg237
    seg238))
    (Path.join seg239
    (Path.join seg240
    seg241))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg242
    (Path.join seg243
    seg244))
    (Path.join seg245
    (Path.join seg246
    seg247)))
    (Path.join (Path.join seg248
    (Path.join seg249
    seg250))
    (Path.join seg251
    (Path.join seg252
    seg253))))
    (Path.join (Path.join (Path.join seg254
    (Path.join seg255
    seg256))
    (Path.join seg257
    (Path.join seg258
    seg259)))
    (Path.join (Path.join seg260
    (Path.join seg261
    seg262))
    (Path.join seg263
    (Path.join seg264
    seg265)))))
    (Path.join (Path.join (Path.join (Path.join seg266
    (Path.join seg267
    seg268))
    (Path.join seg269
    (Path.join seg270
    seg271)))
    (Path.join (Path.join seg272
    (Path.join seg273
    seg274))
    (Path.join seg275
    (Path.join seg276
    seg277))))
    (Path.join (Path.join (Path.join seg278
    (Path.join seg279
    seg280))
    (Path.join seg281
    (Path.join seg282
    seg283)))
    (Path.join (Path.join seg284
    (Path.join seg285
    seg286))
    (Path.join (Path.join seg287
    seg288)
    (Path.join seg289
    seg290)))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg291
    (Path.join seg292
    seg293))
    (Path.join seg294
    (Path.join seg295
    seg296)))
    (Path.join (Path.join seg297
    (Path.join seg298
    seg299))
    (Path.join seg300
    (Path.join seg301
    seg302))))
    (Path.join (Path.join (Path.join seg303
    (Path.join seg304
    seg305))
    (Path.join seg306
    (Path.join seg307
    seg308)))
    (Path.join (Path.join seg309
    (Path.join seg310
    seg311))
    (Path.join seg312
    (Path.join seg313
    seg314)))))
    (Path.join (Path.join (Path.join (Path.join seg315
    (Path.join seg316
    seg317))
    (Path.join seg318
    (Path.join seg319
    seg320)))
    (Path.join (Path.join seg321
    (Path.join seg322
    seg323))
    (Path.join seg324
    (Path.join seg325
    seg326))))
    (Path.join (Path.join (Path.join seg327
    (Path.join seg328
    seg329))
    (Path.join seg330
    (Path.join seg331
    seg332)))
    (Path.join (Path.join seg333
    (Path.join seg334
    seg335))
    (Path.join seg336
    (Path.join seg337
    seg338))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg339
    (Path.join seg340
    seg341))
    (Path.join seg342
    (Path.join seg343
    seg344)))
    (Path.join (Path.join seg345
    (Path.join seg346
    seg347))
    (Path.join seg348
    (Path.join seg349
    seg350))))
    (Path.join (Path.join (Path.join seg351
    (Path.join seg352
    seg353))
    (Path.join seg354
    (Path.join seg355
    seg356)))
    (Path.join (Path.join seg357
    (Path.join seg358
    seg359))
    (Path.join seg360
    (Path.join seg361
    seg362)))))
    (Path.join (Path.join (Path.join (Path.join seg363
    (Path.join seg364
    seg365))
    (Path.join seg366
    (Path.join seg367
    seg368)))
    (Path.join (Path.join seg369
    (Path.join seg370
    seg371))
    (Path.join seg372
    (Path.join seg373
    seg374))))
    (Path.join (Path.join (Path.join seg375
    (Path.join seg376
    seg377))
    (Path.join seg378
    (Path.join seg379
    seg380)))
    (Path.join (Path.join seg381
    (Path.join seg382
    seg383))
    (Path.join (Path.join seg384
    seg385)
    (Path.join seg386
    seg387)))))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg388
    (Path.join seg389
    seg390))
    (Path.join seg391
    (Path.join seg392
    seg393)))
    (Path.join (Path.join seg394
    (Path.join seg395
    seg396))
    (Path.join seg397
    (Path.join seg398
    seg399))))
    (Path.join (Path.join (Path.join seg400
    (Path.join seg401
    seg402))
    (Path.join seg403
    (Path.join seg404
    seg405)))
    (Path.join (Path.join seg406
    (Path.join seg407
    seg408))
    (Path.join seg409
    (Path.join seg410
    seg411)))))
    (Path.join (Path.join (Path.join (Path.join seg412
    (Path.join seg413
    seg414))
    (Path.join seg415
    (Path.join seg416
    seg417)))
    (Path.join (Path.join seg418
    (Path.join seg419
    seg420))
    (Path.join seg421
    (Path.join seg422
    seg423))))
    (Path.join (Path.join (Path.join seg424
    (Path.join seg425
    seg426))
    (Path.join seg427
    (Path.join seg428
    seg429)))
    (Path.join (Path.join seg430
    (Path.join seg431
    seg432))
    (Path.join seg433
    (Path.join seg434
    seg435))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg436
    (Path.join seg437
    seg438))
    (Path.join seg439
    (Path.join seg440
    seg441)))
    (Path.join (Path.join seg442
    (Path.join seg443
    seg444))
    (Path.join seg445
    (Path.join seg446
    seg447))))
    (Path.join (Path.join (Path.join seg448
    (Path.join seg449
    seg450))
    (Path.join seg451
    (Path.join seg452
    seg453)))
    (Path.join (Path.join seg454
    (Path.join seg455
    seg456))
    (Path.join seg457
    (Path.join seg458
    seg459)))))
    (Path.join (Path.join (Path.join (Path.join seg460
    (Path.join seg461
    seg462))
    (Path.join seg463
    (Path.join seg464
    seg465)))
    (Path.join (Path.join seg466
    (Path.join seg467
    seg468))
    (Path.join seg469
    (Path.join seg470
    seg471))))
    (Path.join (Path.join (Path.join seg472
    (Path.join seg473
    seg474))
    (Path.join seg475
    (Path.join seg476
    seg477)))
    (Path.join (Path.join seg478
    (Path.join seg479
    seg480))
    (Path.join (Path.join seg481
    seg482)
    (Path.join seg483
    seg484)))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg485
    (Path.join seg486
    seg487))
    (Path.join seg488
    (Path.join seg489
    seg490)))
    (Path.join (Path.join seg491
    (Path.join seg492
    seg493))
    (Path.join seg494
    (Path.join seg495
    seg496))))
    (Path.join (Path.join (Path.join seg497
    (Path.join seg498
    seg499))
    (Path.join seg500
    (Path.join seg501
    seg502)))
    (Path.join (Path.join seg503
    (Path.join seg504
    seg505))
    (Path.join seg506
    (Path.join seg507
    seg508)))))
    (Path.join (Path.join (Path.join (Path.join seg509
    (Path.join seg510
    seg511))
    (Path.join seg512
    (Path.join seg513
    seg514)))
    (Path.join (Path.join seg515
    (Path.join seg516
    seg517))
    (Path.join seg518
    (Path.join seg519
    seg520))))
    (Path.join (Path.join (Path.join seg521
    (Path.join seg522
    seg523))
    (Path.join seg524
    (Path.join seg525
    seg526)))
    (Path.join (Path.join seg527
    (Path.join seg528
    seg529))
    (Path.join seg530
    (Path.join seg531
    seg532))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg533
    (Path.join seg534
    seg535))
    (Path.join seg536
    (Path.join seg537
    seg538)))
    (Path.join (Path.join seg539
    (Path.join seg540
    seg541))
    (Path.join seg542
    (Path.join seg543
    seg544))))
    (Path.join (Path.join (Path.join seg545
    (Path.join seg546
    seg547))
    (Path.join seg548
    (Path.join seg549
    seg550)))
    (Path.join (Path.join seg551
    (Path.join seg552
    seg553))
    (Path.join seg554
    (Path.join seg555
    seg556)))))
    (Path.join (Path.join (Path.join (Path.join seg557
    (Path.join seg558
    seg559))
    (Path.join seg560
    (Path.join seg561
    seg562)))
    (Path.join (Path.join seg563
    (Path.join seg564
    seg565))
    (Path.join seg566
    (Path.join seg567
    seg568))))
    (Path.join (Path.join (Path.join seg569
    (Path.join seg570
    seg571))
    (Path.join seg572
    (Path.join seg573
    seg574)))
    (Path.join (Path.join seg575
    (Path.join seg576
    seg577))
    (Path.join (Path.join seg578
    seg579)
    (Path.join seg580
    seg581))))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg582
    (Path.join seg583
    seg584))
    (Path.join seg585
    (Path.join seg586
    seg587)))
    (Path.join (Path.join seg588
    (Path.join seg589
    seg590))
    (Path.join seg591
    (Path.join seg592
    seg593))))
    (Path.join (Path.join (Path.join seg594
    (Path.join seg595
    seg596))
    (Path.join seg597
    (Path.join seg598
    seg599)))
    (Path.join (Path.join seg600
    (Path.join seg601
    seg602))
    (Path.join seg603
    (Path.join seg604
    seg605)))))
    (Path.join (Path.join (Path.join (Path.join seg606
    (Path.join seg607
    seg608))
    (Path.join seg609
    (Path.join seg610
    seg611)))
    (Path.join (Path.join seg612
    (Path.join seg613
    seg614))
    (Path.join seg615
    (Path.join seg616
    seg617))))
    (Path.join (Path.join (Path.join seg618
    (Path.join seg619
    seg620))
    (Path.join seg621
    (Path.join seg622
    seg623)))
    (Path.join (Path.join seg624
    (Path.join seg625
    seg626))
    (Path.join seg627
    (Path.join seg628
    seg629))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg630
    (Path.join seg631
    seg632))
    (Path.join seg633
    (Path.join seg634
    seg635)))
    (Path.join (Path.join seg636
    (Path.join seg637
    seg638))
    (Path.join seg639
    (Path.join seg640
    seg641))))
    (Path.join (Path.join (Path.join seg642
    (Path.join seg643
    seg644))
    (Path.join seg645
    (Path.join seg646
    seg647)))
    (Path.join (Path.join seg648
    (Path.join seg649
    seg650))
    (Path.join seg651
    (Path.join seg652
    seg653)))))
    (Path.join (Path.join (Path.join (Path.join seg654
    (Path.join seg655
    seg656))
    (Path.join seg657
    (Path.join seg658
    seg659)))
    (Path.join (Path.join seg660
    (Path.join seg661
    seg662))
    (Path.join seg663
    (Path.join seg664
    seg665))))
    (Path.join (Path.join (Path.join seg666
    (Path.join seg667
    seg668))
    (Path.join seg669
    (Path.join seg670
    seg671)))
    (Path.join (Path.join seg672
    (Path.join seg673
    seg674))
    (Path.join (Path.join seg675
    seg676)
    (Path.join seg677
    seg678)))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg679
    (Path.join seg680
    seg681))
    (Path.join seg682
    (Path.join seg683
    seg684)))
    (Path.join (Path.join seg685
    (Path.join seg686
    seg687))
    (Path.join seg688
    (Path.join seg689
    seg690))))
    (Path.join (Path.join (Path.join seg691
    (Path.join seg692
    seg693))
    (Path.join seg694
    (Path.join seg695
    seg696)))
    (Path.join (Path.join seg697
    (Path.join seg698
    seg699))
    (Path.join seg700
    (Path.join seg701
    seg702)))))
    (Path.join (Path.join (Path.join (Path.join seg703
    (Path.join seg704
    seg705))
    (Path.join seg706
    (Path.join seg707
    seg708)))
    (Path.join (Path.join seg709
    (Path.join seg710
    seg711))
    (Path.join seg712
    (Path.join seg713
    seg714))))
    (Path.join (Path.join (Path.join seg715
    (Path.join seg716
    seg717))
    (Path.join seg718
    (Path.join seg719
    seg720)))
    (Path.join (Path.join seg721
    (Path.join seg722
    seg723))
    (Path.join seg724
    (Path.join seg725
    seg726))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg727
    (Path.join seg728
    seg729))
    (Path.join seg730
    (Path.join seg731
    seg732)))
    (Path.join (Path.join seg733
    (Path.join seg734
    seg735))
    (Path.join seg736
    (Path.join seg737
    seg738))))
    (Path.join (Path.join (Path.join seg739
    (Path.join seg740
    seg741))
    (Path.join seg742
    (Path.join seg743
    seg744)))
    (Path.join (Path.join seg745
    (Path.join seg746
    seg747))
    (Path.join seg748
    (Path.join seg749
    seg750)))))
    (Path.join (Path.join (Path.join (Path.join seg751
    (Path.join seg752
    seg753))
    (Path.join seg754
    (Path.join seg755
    seg756)))
    (Path.join (Path.join seg757
    (Path.join seg758
    seg759))
    (Path.join seg760
    (Path.join seg761
    seg762))))
    (Path.join (Path.join (Path.join seg763
    (Path.join seg764
    seg765))
    (Path.join seg766
    (Path.join seg767
    seg768)))
    (Path.join (Path.join seg769
    (Path.join seg770
    seg771))
    (Path.join (Path.join seg772
    seg773)
    (Path.join seg774
    seg775))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg776 : Path second
    ⟨2220400,2662412,2838159,2838165,2838143,2662418,2662412,15809,2334⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg777 : Path ⟨2220400,2662412,2838159,2838165,2838143,2662418,2662412,15809,2334⟩
    ⟨2223200,2665742,2841723,2841785,2841727,2665597,2665742,15834,2338⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg778 : Path ⟨2223200,2665742,2841723,2841785,2841727,2665597,2665742,15834,2338⟩
    ⟨2226000,2669134,2845281,2845310,2845297,2669062,2669134,15862,2343⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg779 : Path ⟨2226000,2669134,2845281,2845310,2845297,2669062,2669134,15862,2343⟩
    ⟨2228800,2672452,2848863,2848950,2848874,2672263,2672452,15881,2345⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg780 : Path ⟨2228800,2672452,2848863,2848950,2848874,2672263,2672452,15881,2345⟩
    ⟨2231600,2675816,2852469,2852495,2852458,2675717,2852469,15896,2346⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg781 : Path ⟨2231600,2675816,2852469,2852495,2852458,2675717,2852469,15896,2346⟩
    ⟨2234400,2679104,2856081,2856100,2856084,2679116,2679104,15914,2349⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg782 : Path ⟨2234400,2679104,2856081,2856100,2856084,2679116,2679104,15914,2349⟩
    ⟨2237200,2682466,2859648,2859675,2859661,2682482,2682466,15935,2355⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg783 : Path ⟨2237200,2682466,2859648,2859675,2859661,2682482,2682466,15935,2355⟩
    ⟨2240000,2685832,2863242,2863260,2863259,2685793,2685832,15948,2357⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg784 : Path ⟨2240000,2685832,2863242,2863260,2863259,2685793,2685832,15948,2357⟩
    ⟨2242800,2689228,2866803,2866855,2866787,2689159,2689228,15965,2360⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg785 : Path ⟨2242800,2689228,2866803,2866855,2866787,2689159,2689228,15965,2360⟩
    ⟨2245600,2692552,2870382,2870470,2870378,2692514,2870470,15985,2362⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg786 : Path ⟨2245600,2692552,2870382,2870470,2870378,2692514,2870470,15985,2362⟩
    ⟨2248400,2695904,2874009,2874010,2874004,2695891,2874009,15998,2363⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg787 : Path ⟨2248400,2695904,2874009,2874010,2874004,2695891,2874009,15998,2363⟩
    ⟨2251200,2699252,2877534,2877655,2877567,2699191,2877655,16022,2366⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg788 : Path ⟨2251200,2699252,2877534,2877655,2877567,2699191,2877655,16022,2366⟩
    ⟨2254000,2702624,2881128,2881180,2881144,2702557,2881180,16045,2371⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg789 : Path ⟨2254000,2702624,2881128,2881180,2881144,2702557,2881180,16045,2371⟩
    ⟨2256800,2705998,2884689,2884750,2884686,2705791,2884689,16073,2377⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg790 : Path ⟨2256800,2705998,2884689,2884750,2884686,2705791,2884689,16073,2377⟩
    ⟨2259600,2709376,2888244,2888315,2888228,2709388,2888315,16095,2380⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg791 : Path ⟨2259600,2709376,2888244,2888315,2888228,2709388,2888315,16095,2380⟩
    ⟨2262400,2712838,2891796,2891820,2891791,2712853,2891820,16113,2380⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg792 : Path ⟨2262400,2712838,2891796,2891820,2891791,2712853,2891820,16113,2380⟩
    ⟨2265200,2716184,2895378,2895400,2895389,2716186,2716184,16134,2382⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg793 : Path ⟨2265200,2716184,2895378,2895400,2895389,2716186,2716184,16134,2382⟩
    ⟨2268000,2719544,2898963,2898990,2898952,2719541,2719544,16151,2384⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg794 : Path ⟨2268000,2719544,2898963,2898990,2898952,2719541,2719544,16151,2384⟩
    ⟨2270800,2722898,2902548,2902550,2902543,2722841,2902550,16174,2389⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg795 : Path ⟨2270800,2722898,2902548,2902550,2902543,2722841,2902550,16174,2389⟩
    ⟨2273600,2726306,2906088,2906110,2906120,2726251,2906088,16194,2393⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg796 : Path ⟨2273600,2726306,2906088,2906110,2906120,2726251,2906088,16194,2393⟩
    ⟨2276400,2729758,2909631,2909630,2909627,2729683,2729758,16219,2396⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg797 : Path ⟨2276400,2729758,2909631,2909630,2909627,2729683,2729758,16219,2396⟩
    ⟨2279200,2733076,2913207,2913215,2913218,2733049,2733076,16246,2400⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg798 : Path ⟨2279200,2733076,2913207,2913215,2913218,2733049,2733076,16246,2400⟩
    ⟨2282000,2736362,2916801,2916870,2916802,2736371,2916801,16265,2400⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg799 : Path ⟨2282000,2736362,2916801,2916870,2916802,2736371,2916801,16265,2400⟩
    ⟨2284800,2739712,2920404,2920450,2920407,2739517,2920450,16281,2404⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg800 : Path ⟨2284800,2739712,2920404,2920450,2920407,2739517,2920450,16281,2404⟩
    ⟨2287600,2743066,2923971,2924025,2923977,2743147,2743066,16299,2407⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg801 : Path ⟨2287600,2743066,2923971,2924025,2923977,2743147,2743066,16299,2407⟩
    ⟨2290400,2746322,2927607,2927640,2927624,2746249,2927624,16321,2410⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg802 : Path ⟨2290400,2746322,2927607,2927640,2927624,2746249,2927624,16321,2410⟩
    ⟨2293200,2749718,2931171,2931220,2931152,2749681,2749718,16339,2412⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg803 : Path ⟨2293200,2749718,2931171,2931220,2931152,2749681,2749718,16339,2412⟩
    ⟨2296000,2753054,2934762,2934780,2934764,2753069,2934780,16361,2415⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg804 : Path ⟨2296000,2753054,2934762,2934780,2934764,2753069,2934780,16361,2415⟩
    ⟨2298800,2756434,2938329,2938325,2938320,2756347,2756434,16389,2420⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg805 : Path ⟨2298800,2756434,2938329,2938325,2938320,2756347,2756434,16389,2420⟩
    ⟨2301600,2759698,2941893,2942025,2941897,2759713,2759698,16410,2423⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg806 : Path ⟨2301600,2759698,2941893,2942025,2941897,2759713,2759698,16410,2423⟩
    ⟨2304400,2762996,2945514,2945615,2945516,2762903,2945615,16432,2425⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg807 : Path ⟨2304400,2762996,2945514,2945615,2945516,2762903,2945615,16432,2425⟩
    ⟨2307200,2766334,2949117,2949190,2949128,2766214,2949117,16448,2429⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg808 : Path ⟨2307200,2766334,2949117,2949190,2949128,2766214,2949117,16448,2429⟩
    ⟨2310000,2769776,2952666,2952740,2952656,2769701,2952740,16464,2430⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg809 : Path ⟨2310000,2769776,2952666,2952740,2952656,2769701,2952740,16464,2430⟩
    ⟨2312800,2773054,2956263,2956345,2956268,2773111,2773054,16489,2432⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg810 : Path ⟨2312800,2773054,2956263,2956345,2956268,2773111,2773054,16489,2432⟩
    ⟨2315600,2776412,2959848,2959930,2959859,2776411,2776412,16506,2432⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg811 : Path ⟨2315600,2776412,2959848,2959930,2959859,2776411,2776412,16506,2432⟩
    ⟨2318400,2779768,2963448,2963515,2963401,2779766,2963515,16523,2435⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg812 : Path ⟨2318400,2779768,2963448,2963515,2963401,2779766,2963515,16523,2435⟩
    ⟨2321200,2783066,2967054,2967105,2967034,2782967,2783066,16546,2437⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg813 : Path ⟨2321200,2783066,2967054,2967105,2967034,2782967,2783066,16546,2437⟩
    ⟨2324000,2786402,2970621,2970665,2970611,2786443,2786402,16574,2442⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg814 : Path ⟨2324000,2786402,2970621,2970665,2970611,2786443,2786402,16574,2442⟩
    ⟨2326800,2789774,2974197,2974240,2974174,2789809,2789774,16593,2446⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg815 : Path ⟨2326800,2789774,2974197,2974240,2974174,2789809,2789774,16593,2446⟩
    ⟨2329600,2793212,2977758,2977765,2977751,2793197,2793212,16611,2447⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg816 : Path ⟨2329600,2793212,2977758,2977765,2977751,2793197,2793212,16611,2447⟩
    ⟨2332400,2796572,2981337,2981340,2981342,2796497,2981337,16632,2451⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg817 : Path ⟨2332400,2796572,2981337,2981340,2981342,2796497,2981337,16632,2451⟩
    ⟨2335200,2799968,2984874,2984940,2984877,2799896,2984940,16653,2452⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg818 : Path ⟨2335200,2799968,2984874,2984940,2984877,2799896,2984940,16653,2452⟩
    ⟨2338000,2803364,2988438,2988490,2988447,2803361,2988490,16672,2456⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg819 : Path ⟨2338000,2803364,2988438,2988490,2988447,2803361,2988490,16672,2456⟩
    ⟨2340800,2806714,2992041,2992070,2992052,2806628,2992041,16688,2459⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg820 : Path ⟨2340800,2806714,2992041,2992070,2992052,2806628,2992041,16688,2459⟩
    ⟨2343600,2810102,2995584,2995630,2995587,2810071,2995630,16714,2463⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg821 : Path ⟨2343600,2810102,2995584,2995630,2995587,2810071,2995630,16714,2463⟩
    ⟨2346400,2813488,2999148,2999160,2999129,2813459,2999160,16743,2465⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg822 : Path ⟨2346400,2813488,2999148,2999160,2999129,2813459,2999160,16743,2465⟩
    ⟨2349200,2816846,3002733,3002760,3002734,2816803,3002734,16757,2465⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg823 : Path ⟨2349200,2816846,3002733,3002760,3002734,2816803,3002734,16757,2465⟩
    ⟨2352000,2820232,3006306,3006340,3006297,2820169,3006340,16773,2468⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg824 : Path ⟨2352000,2820232,3006306,3006340,3006297,2820169,3006340,16773,2468⟩
    ⟨2354800,2823566,3009882,3009950,3009874,2823568,3009950,16791,2471⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg825 : Path ⟨2354800,2823566,3009882,3009950,3009874,2823568,3009950,16791,2471⟩
    ⟨2357600,2826914,3013473,3013550,3013458,2826857,3013473,16808,2475⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg826 : Path ⟨2357600,2826914,3013473,3013550,3013458,2826857,3013473,16808,2475⟩
    ⟨2360400,2830252,3017061,3017120,3017063,2830201,2830252,16829,2476⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg827 : Path ⟨2360400,2830252,3017061,3017120,3017063,2830201,2830252,16829,2476⟩
    ⟨2363200,2833562,3020649,3020715,3020682,2833534,2833562,16852,2479⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg828 : Path ⟨2363200,2833562,3020649,3020715,3020682,2833534,2833562,16852,2479⟩
    ⟨2366000,2836954,3024234,3024250,3024224,2836867,3024234,16874,2483⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg829 : Path ⟨2366000,2836954,3024234,3024250,3024224,2836867,3024234,16874,2483⟩
    ⟨2368800,2840324,3027798,3027855,3027794,2840288,3027855,16890,2485⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg830 : Path ⟨2368800,2840324,3027798,3027855,3027794,2840288,3027855,16890,2485⟩
    ⟨2371600,2843668,3031401,3031425,3031399,2843621,2843668,16907,2488⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg831 : Path ⟨2371600,2843668,3031401,3031425,3031399,2843621,2843668,16907,2488⟩
    ⟨2374400,2847058,3034962,3034970,3034955,2847053,3034962,16930,2491⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg832 : Path ⟨2374400,2847058,3034962,3034970,3034955,2847053,3034962,16930,2491⟩
    ⟨2377200,2850418,3038544,3038570,3038539,2850353,3038570,16945,2491⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg833 : Path ⟨2377200,2850418,3038544,3038570,3038539,2850353,3038570,16945,2491⟩
    ⟨2380000,2853808,3042111,3042135,3042109,2853719,2853808,16965,2492⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg834 : Path ⟨2380000,2853808,3042111,3042135,3042109,2853719,2853808,16965,2492⟩
    ⟨2382800,2857186,3045669,3045720,3045672,2857129,3045672,16984,2496⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg835 : Path ⟨2382800,2857186,3045669,3045720,3045672,2857129,3045672,16984,2496⟩
    ⟨2385600,2860498,3049257,3049345,3049256,2860462,2860498,17002,2499⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg836 : Path ⟨2385600,2860498,3049257,3049345,3049256,2860462,2860498,17002,2499⟩
    ⟨2388400,2863832,3052836,3052925,3052854,2863817,2863832,17028,2502⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg837 : Path ⟨2388400,2863832,3052836,3052925,3052854,2863817,2863832,17028,2502⟩
    ⟨2391200,2867156,3056454,3056470,3056452,2867161,3056454,17050,2504⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg838 : Path ⟨2391200,2867156,3056454,3056470,3056452,2867161,3056454,17050,2504⟩
    ⟨2394000,2870446,3060054,3060065,3060071,2870428,3060065,17074,2505⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg839 : Path ⟨2394000,2870446,3060054,3060065,3060071,2870428,3060065,17074,2505⟩
    ⟨2396800,2873708,3063624,3063765,3063627,2873684,2873708,17099,2507⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg840 : Path ⟨2396800,2873708,3063624,3063765,3063627,2873684,2873708,17099,2507⟩
    ⟨2399600,2877074,3067263,3067280,3067246,2877061,3067263,17112,2509⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg841 : Path ⟨2399600,2877074,3067263,3067280,3067246,2877061,3067263,17112,2509⟩
    ⟨2402400,2880404,3070848,3070890,3070879,2880229,3070890,17128,2511⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg842 : Path ⟨2402400,2880404,3070848,3070890,3070879,2880229,3070890,17128,2511⟩
    ⟨2405200,2883836,3074412,3074425,3074414,2883793,2883836,17143,2514⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg843 : Path ⟨2405200,2883836,3074412,3074425,3074414,2883793,2883836,17143,2514⟩
    ⟨2408000,2887214,3077976,3078030,3077963,2887181,2887214,17159,2514⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg844 : Path ⟨2408000,2887214,3077976,3078030,3077963,2887181,2887214,17159,2514⟩
    ⟨2410800,2890522,3081567,3081635,3081582,2890481,2890522,17179,2516⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg845 : Path ⟨2410800,2890522,3081567,3081635,3081582,2890481,2890522,17179,2516⟩
    ⟨2413600,2893852,3085164,3085205,3085166,2893847,3085205,17203,2521⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg846 : Path ⟨2413600,2893852,3085164,3085205,3085166,2893847,3085205,17203,2521⟩
    ⟨2416400,2897156,3088758,3088790,3088771,2897114,2897156,17230,2523⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg847 : Path ⟨2416400,2897156,3088758,3088790,3088771,2897114,2897156,17230,2523⟩
    ⟨2419200,2900468,3092331,3092415,3092348,2900381,2900468,17253,2527⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg848 : Path ⟨2419200,2900468,3092331,3092415,3092348,2900381,2900468,17253,2527⟩
    ⟨2422000,2903888,3095886,3095975,3095904,2903857,2903888,17269,2531⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg849 : Path ⟨2422000,2903888,3095886,3095975,3095904,2903857,2903888,17269,2531⟩
    ⟨2424800,2907286,3099444,3099550,3099446,2907278,3099444,17288,2532⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg850 : Path ⟨2424800,2907286,3099444,3099550,3099446,2907278,3099444,17288,2532⟩
    ⟨2427600,2910652,3103008,3103155,3103002,2910611,3103155,17308,2534⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg851 : Path ⟨2427600,2910652,3103008,3103155,3103002,2910611,3103155,17308,2534⟩
    ⟨2430400,2913982,3106644,3106675,3106628,2914021,2913982,17326,2534⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg852 : Path ⟨2430400,2913982,3106644,3106675,3106628,2914021,2913982,17326,2534⟩
    ⟨2433200,2917346,3110208,3110290,3110219,2917211,2917346,17343,2536⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg853 : Path ⟨2433200,2917346,3110208,3110290,3110219,2917211,2917346,17343,2536⟩
    ⟨2436000,2920696,3113823,3113815,3113824,2920709,2920696,17360,2538⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg854 : Path ⟨2436000,2920696,3113823,3113815,3113824,2920709,2920696,17360,2538⟩
    ⟨2438800,2923988,3117414,3117465,3117394,2923943,2923988,17382,2541⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg855 : Path ⟨2438800,2923988,3117414,3117465,3117394,2923943,2923988,17382,2541⟩
    ⟨2441600,2927356,3120981,3121025,3120964,2927408,2927356,17404,2545⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg856 : Path ⟨2441600,2927356,3120981,3121025,3120964,2927408,2927356,17404,2545⟩
    ⟨2444400,2930684,3124581,3124615,3124583,2930609,2930684,17424,2549⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg857 : Path ⟨2444400,2930684,3124581,3124615,3124583,2930609,2930684,17424,2549⟩
    ⟨2447200,2934052,3128154,3128200,3128146,2933909,3128200,17444,2551⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg858 : Path ⟨2447200,2934052,3128154,3128200,3128146,2933909,3128200,17444,2551⟩
    ⟨2450000,2937346,3131748,3131805,3131758,2937253,3131748,17465,2552⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg859 : Path ⟨2450000,2937346,3131748,3131805,3131758,2937253,3131748,17465,2552⟩
    ⟨2452800,2940752,3135306,3135380,3135293,2940718,3135380,17485,2556⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg860 : Path ⟨2452800,2940752,3135306,3135380,3135293,2940718,3135380,17485,2556⟩
    ⟨2455600,2944204,3138846,3138855,3138842,2944216,2944204,17511,2559⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg861 : Path ⟨2455600,2944204,3138846,3138855,3138842,2944216,2944204,17511,2559⟩
    ⟨2458400,2947556,3142431,3142470,3142412,2947538,3142431,17528,2562⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg862 : Path ⟨2458400,2947556,3142431,3142470,3142412,2947538,3142431,17528,2562⟩
    ⟨2461200,2950868,3146028,3146070,3146059,2950673,3146070,17544,2563⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg863 : Path ⟨2461200,2950868,3146028,3146070,3146059,2950673,3146070,17544,2563⟩
    ⟨2464000,2954318,3149586,3149590,3149587,2954303,3149590,17561,2565⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg864 : Path ⟨2464000,2954318,3149586,3149590,3149587,2954303,3149590,17561,2565⟩
    ⟨2466800,2957642,3153156,3153210,3153157,2957581,2957642,17585,2571⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg865 : Path ⟨2466800,2957642,3153156,3153210,3153157,2957581,2957642,17585,2571⟩
    ⟨2469600,2960978,3156753,3156800,3156769,2960936,2960978,17601,2574⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg866 : Path ⟨2469600,2960978,3156753,3156800,3156769,2960936,2960978,17601,2574⟩
    ⟨2472400,2964392,3160326,3160335,3160304,2964368,2964392,17621,2582⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg867 : Path ⟨2472400,2964392,3160326,3160335,3160304,2964368,2964392,17621,2582⟩
    ⟨2475200,2967758,3163896,3163915,3163902,2967767,3163915,17638,2585⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg868 : Path ⟨2475200,2967758,3163896,3163915,3163902,2967767,3163915,17638,2585⟩
    ⟨2478000,2971054,3167484,3167555,3167479,2971012,3167555,17659,2589⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg869 : Path ⟨2478000,2971054,3167484,3167555,3167479,2971012,3167555,17659,2589⟩
    ⟨2480800,2974358,3171111,3171115,3171098,2974367,2974358,17680,2591⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg870 : Path ⟨2480800,2974358,3171111,3171115,3171098,2974367,2974358,17680,2591⟩
    ⟨2483600,2977712,3174678,3174700,3174710,2977711,3174678,17700,2593⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg871 : Path ⟨2483600,2977712,3174678,3174700,3174710,2977711,3174678,17700,2593⟩
    ⟨2486400,2981036,3178248,3178305,3178273,2981044,2981036,17725,2595⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg872 : Path ⟨2486400,2981036,3178248,3178305,3178273,2981044,2981036,17725,2595⟩
    ⟨2489200,2984356,3181866,3181890,3181829,2984344,3181890,17746,2595⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg873 : Path ⟨2489200,2984356,3181866,3181890,3181829,2984344,3181890,17746,2595⟩
    ⟨2492000,2987786,3185397,3185460,3185392,2987798,3185392,17764,2597⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg874 : Path ⟨2492000,2987786,3185397,3185460,3185392,2987798,3185392,17764,2597⟩
    ⟨2494800,2991164,3188991,3188995,3188983,2991109,2991164,17784,2602⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg875 : Path ⟨2494800,2991164,3188991,3188995,3188983,2991109,2991164,17784,2602⟩
    ⟨2497600,2994536,3192558,3192570,3192539,2994541,3192570,17804,2604⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg876 : Path ⟨2497600,2994536,3192558,3192570,3192539,2994541,3192570,17804,2604⟩
    ⟨2500400,2997952,3196101,3196140,3196088,2997874,3196101,17827,2606⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg877 : Path ⟨2500400,2997952,3196101,3196140,3196088,2997874,3196101,17827,2606⟩
    ⟨2503200,3001276,3199692,3199710,3199693,3001207,3199710,17848,2609⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg878 : Path ⟨2503200,3001276,3199692,3199710,3199693,3001207,3199710,17848,2609⟩
    ⟨2506000,3004718,3203232,3203280,3203228,3004661,3203280,17864,2612⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg879 : Path ⟨2506000,3004718,3203232,3203280,3203228,3004661,3203280,17864,2612⟩
    ⟨2508800,3008008,3206823,3206945,3206791,3007939,3008008,17882,2616⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg880 : Path ⟨2508800,3008008,3206823,3206945,3206791,3007939,3008008,17882,2616⟩
    ⟨2511600,3011336,3210444,3210460,3210438,3011327,3210460,17905,2621⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg881 : Path ⟨2511600,3011336,3210444,3210460,3210438,3011327,3210460,17905,2621⟩
    ⟨2514400,3014666,3214023,3214075,3214022,3014561,3014666,17927,2625⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg882 : Path ⟨2514400,3014666,3214023,3214075,3214022,3014561,3014666,17927,2625⟩
    ⟨2517200,3017978,3217632,3217660,3217634,3017993,3217632,17942,2629⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg883 : Path ⟨2517200,3017978,3217632,3217660,3217634,3017993,3217632,17942,2629⟩
    ⟨2520000,3021394,3221187,3221230,3221183,3021293,3021394,17960,2631⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg884 : Path ⟨2520000,3021394,3221187,3221230,3221183,3021293,3021394,17960,2631⟩
    ⟨2522800,3024706,3224784,3224825,3224809,3024571,3224825,17980,2635⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg885 : Path ⟨2522800,3024706,3224784,3224825,3224809,3024571,3224825,17980,2635⟩
    ⟨2525600,3028054,3228366,3228410,3228379,3027959,3028054,18001,2639⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg886 : Path ⟨2525600,3028054,3228366,3228410,3228379,3027959,3028054,18001,2639⟩
    ⟨2528400,3031328,3231978,3232015,3231977,3031237,3232015,18026,2642⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg887 : Path ⟨2528400,3031328,3231978,3232015,3231977,3031237,3232015,18026,2642⟩
    ⟨2531200,3034742,3235539,3235555,3235547,3034757,3034742,18045,2645⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg888 : Path ⟨2531200,3034742,3235539,3235555,3235547,3034757,3034742,18045,2645⟩
    ⟨2534000,3038092,3239127,3239140,3239138,3038068,3239127,18062,2648⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg889 : Path ⟨2534000,3038092,3239127,3239140,3239138,3038068,3239127,18062,2648⟩
    ⟨2536800,3041464,3242688,3242750,3242687,3041456,3242750,18081,2653⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg890 : Path ⟨2536800,3041464,3242688,3242750,3242687,3041456,3242750,18081,2653⟩
    ⟨2539600,3044836,3246246,3246345,3246243,3044767,3044836,18101,2654⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg891 : Path ⟨2539600,3044836,3246246,3246345,3246243,3044767,3044836,18101,2654⟩
    ⟨2542400,3048172,3249852,3249885,3249869,3048067,3048172,18123,2657⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg892 : Path ⟨2542400,3048172,3249852,3249885,3249869,3048067,3048172,18123,2657⟩
    ⟨2545200,3051464,3253449,3253515,3253432,3051389,3051464,18144,2658⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg893 : Path ⟨2545200,3051464,3253449,3253515,3253432,3051389,3051464,18144,2658⟩
    ⟨2548000,3054902,3257007,3257015,3257002,3054931,3054902,18166,2664⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg894 : Path ⟨2548000,3054902,3257007,3257015,3257002,3054931,3054902,18166,2664⟩
    ⟨2550800,3058318,3260541,3260565,3260551,3058352,3058318,18188,2666⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg895 : Path ⟨2550800,3058318,3260541,3260565,3260551,3058352,3058318,18188,2666⟩
    ⟨2553600,3061636,3264147,3264170,3264142,3061619,3061636,18207,2668⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg896 : Path ⟨2553600,3061636,3264147,3264170,3264142,3061619,3061636,18207,2668⟩
    ⟨2556400,3065096,3267669,3267695,3267684,3065117,3065096,18230,2671⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg897 : Path ⟨2556400,3065096,3267669,3267695,3267684,3065117,3065096,18230,2671⟩
    ⟨2559200,3068456,3271203,3271355,3271219,3068329,3068456,18251,2674⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg898 : Path ⟨2559200,3068456,3271203,3271355,3271219,3068329,3068456,18251,2674⟩
    ⟨2562000,3071854,3274821,3274835,3274824,3071827,3071854,18267,2675⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg899 : Path ⟨2562000,3071854,3274821,3274835,3274824,3071827,3071854,18267,2675⟩
    ⟨2564800,3075262,3278346,3278450,3278303,3075281,3278450,18288,2678⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg900 : Path ⟨2564800,3075262,3278346,3278450,3278303,3075281,3278450,18288,2678⟩
    ⟨2567600,3078616,3281913,3282035,3281929,3078526,3078616,18310,2682⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg901 : Path ⟨2567600,3078616,3281913,3282035,3281929,3078526,3078616,18310,2682⟩
    ⟨2570400,3081908,3285486,3285700,3285499,3081892,3285700,18328,2684⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg902 : Path ⟨2570400,3081908,3285486,3285700,3285499,3081892,3285700,18328,2684⟩
    ⟨2573200,3085186,3289074,3289355,3289076,3085192,3289355,18350,2688⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg903 : Path ⟨2573200,3085186,3289074,3289355,3289076,3085192,3289355,18350,2688⟩
    ⟨2576000,3088492,3292698,3292950,3292667,3088481,3088492,18369,2688⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg904 : Path ⟨2576000,3088492,3292698,3292950,3292667,3088481,3088492,18369,2688⟩
    ⟨2578800,3091768,3296319,3296550,3296314,3091748,3296319,18388,2691⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg905 : Path ⟨2578800,3091768,3296319,3296550,3296314,3091748,3296319,18388,2691⟩
    ⟨2581600,3095182,3299892,3300065,3299898,3095158,3095182,18408,2696⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg906 : Path ⟨2581600,3095182,3299892,3300065,3299898,3095158,3095182,18408,2696⟩
    ⟨2584400,3098554,3303456,3303610,3303468,3098513,3303610,18434,2702⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg907 : Path ⟨2584400,3098554,3303456,3303610,3303468,3098513,3303610,18434,2702⟩
    ⟨2587200,3101942,3307068,3307100,3307052,3101857,3307100,18460,2707⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg908 : Path ⟨2587200,3101942,3307068,3307100,3307052,3101857,3307100,18460,2707⟩
    ⟨2590000,3105304,3310617,3310675,3310622,3105289,3105304,18485,2709⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg909 : Path ⟨2590000,3105304,3310617,3310675,3310622,3105289,3105304,18485,2709⟩
    ⟨2592800,3108604,3314223,3314280,3314262,3108523,3314262,18502,2713⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg910 : Path ⟨2592800,3108604,3314223,3314280,3314262,3108523,3314262,18502,2713⟩
    ⟨2595600,3111968,3317808,3317850,3317839,3111823,3317850,18521,2717⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg911 : Path ⟨2595600,3111968,3317808,3317850,3317839,3111823,3317850,18521,2717⟩
    ⟨2598400,3115358,3321354,3321435,3321346,3115321,3115358,18546,2719⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg912 : Path ⟨2598400,3115358,3321354,3321435,3321346,3115321,3115358,18546,2719⟩
    ⟨2601200,3118624,3324984,3325020,3325014,3118489,3325020,18568,2720⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg913 : Path ⟨2601200,3118624,3324984,3325020,3325014,3118489,3325020,18568,2720⟩
    ⟨2604000,3122008,3328554,3328575,3328556,3121976,3328575,18590,2723⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg914 : Path ⟨2604000,3122008,3328554,3328575,3328556,3121976,3328575,18590,2723⟩
    ⟨2606800,3125404,3332124,3332135,3332119,3125386,3332135,18608,2724⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg915 : Path ⟨2606800,3125404,3332124,3332135,3332119,3125386,3332135,18608,2724⟩
    ⟨2609600,3128806,3335673,3335720,3335668,3128752,3335673,18627,2726⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg916 : Path ⟨2609600,3128806,3335673,3335720,3335668,3128752,3335673,18627,2726⟩
    ⟨2612400,3132092,3339288,3339300,3339301,3132107,3132092,18648,2730⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg917 : Path ⟨2612400,3132092,3339288,3339300,3339301,3132107,3132092,18648,2730⟩
    ⟨2615200,3135416,3342876,3342900,3342857,3135451,3342900,18672,2734⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg918 : Path ⟨2615200,3135416,3342876,3342900,3342857,3135451,3342900,18672,2734⟩
    ⟨2618000,3138832,3346434,3346465,3346441,3138773,3138832,18688,2737⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg919 : Path ⟨2618000,3138832,3346434,3346465,3346441,3138773,3138832,18688,2737⟩
    ⟨2620800,3142274,3349971,3350025,3349983,3142249,3142274,18703,2739⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg920 : Path ⟨2620800,3142274,3349971,3350025,3349983,3142249,3142274,18703,2739⟩
    ⟨2623600,3145678,3353547,3353555,3353518,3145637,3145678,18725,2740⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg921 : Path ⟨2623600,3145678,3353547,3353555,3353518,3145637,3145678,18725,2740⟩
    ⟨2626400,3149042,3357114,3357130,3357116,3149003,3149042,18745,2742⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg922 : Path ⟨2626400,3149042,3357114,3357130,3357116,3149003,3149042,18745,2742⟩
    ⟨2629200,3152414,3360684,3360705,3360672,3152369,3360705,18769,2746⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg923 : Path ⟨2629200,3152414,3360684,3360705,3360672,3152369,3360705,18769,2746⟩
    ⟨2632000,3155762,3364263,3364285,3364249,3155746,3155762,18790,2751⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg924 : Path ⟨2632000,3155762,3364263,3364285,3364249,3155746,3155762,18790,2751⟩
    ⟨2634800,3159182,3367812,3367820,3367805,3159167,3367812,18812,2754⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg925 : Path ⟨2634800,3159182,3367812,3367820,3367805,3159167,3367812,18812,2754⟩
    ⟨2637600,3162542,3371394,3371400,3371389,3162401,3162542,18832,2757⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg926 : Path ⟨2637600,3162542,3371394,3371400,3371389,3162401,3162542,18832,2757⟩
    ⟨2640400,3165914,3374934,3374990,3374931,3165899,3374990,18857,2761⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg927 : Path ⟨2640400,3165914,3374934,3374990,3374931,3165899,3374990,18857,2761⟩
    ⟨2643200,3169228,3378549,3378570,3378536,3169199,3378549,18876,2764⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg928 : Path ⟨2643200,3169228,3378549,3378570,3378536,3169199,3378549,18876,2764⟩
    ⟨2646000,3172598,3382122,3382145,3382134,3172543,3382145,18894,2766⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg929 : Path ⟨2646000,3172598,3382122,3382145,3382134,3172543,3382145,18894,2766⟩
    ⟨2648800,3175964,3385671,3385805,3385669,3175931,3175964,18908,2768⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg930 : Path ⟨2648800,3175964,3385671,3385805,3385669,3175931,3175964,18908,2768⟩
    ⟨2651600,3179282,3389286,3389360,3389281,3179308,3179282,18928,2769⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg931 : Path ⟨2651600,3179282,3389286,3389360,3389281,3179308,3179282,18928,2769⟩
    ⟨2654400,3182576,3392847,3393025,3392858,3182509,3182576,18955,2772⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg932 : Path ⟨2654400,3182576,3392847,3393025,3392858,3182509,3182576,18955,2772⟩
    ⟨2657200,3185962,3396492,3396495,3396491,3185941,3185962,18966,2774⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg933 : Path ⟨2657200,3185962,3396492,3396495,3396491,3185941,3185962,18966,2774⟩
    ⟨2660000,3189268,3400077,3400135,3400096,3189197,3400077,18984,2777⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg934 : Path ⟨2660000,3189268,3400077,3400135,3400096,3189197,3400077,18984,2777⟩
    ⟨2662800,3192544,3403704,3403755,3403687,3192541,3403755,19002,2782⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg935 : Path ⟨2662800,3192544,3403704,3403755,3403687,3192541,3403755,19002,2782⟩
    ⟨2665600,3195968,3407238,3407295,3407236,3195973,3195968,19026,2787⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg936 : Path ⟨2665600,3195968,3407238,3407295,3407236,3195973,3195968,19026,2787⟩
    ⟨2668400,3199292,3410808,3410920,3410813,3199229,3199292,19048,2790⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg937 : Path ⟨2668400,3199292,3410808,3410920,3410813,3199229,3199292,19048,2790⟩
    ⟨2671200,3202606,3414432,3414465,3414418,3202573,3414465,19071,2791⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg938 : Path ⟨2671200,3202606,3414432,3414465,3414418,3202573,3414465,19071,2791⟩
    ⟨2674000,3206002,3418011,3418025,3418009,3205994,3206002,19086,2792⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg939 : Path ⟨2674000,3206002,3418011,3418025,3418009,3205994,3206002,19086,2792⟩
    ⟨2676800,3209324,3421599,3421650,3421607,3209294,3421607,19102,2792⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg940 : Path ⟨2676800,3209324,3421599,3421650,3421607,3209294,3421607,19102,2792⟩
    ⟨2679600,3212702,3425157,3425215,3425149,3212792,3212702,19123,2795⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg941 : Path ⟨2679600,3212702,3425157,3425215,3425149,3212792,3212702,19123,2795⟩
    ⟨2682400,3216082,3428718,3428820,3428677,3216092,3428820,19144,2795⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg942 : Path ⟨2682400,3216082,3428718,3428820,3428677,3216092,3428820,19144,2795⟩
    ⟨2685200,3219494,3432267,3432365,3432268,3219458,3219494,19166,2798⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg943 : Path ⟨2685200,3219494,3432267,3432365,3432268,3219458,3219494,19166,2798⟩
    ⟨2688000,3222794,3435888,3435955,3435887,3222769,3435955,19184,2801⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg944 : Path ⟨2688000,3222794,3435888,3435955,3435887,3222769,3435955,19184,2801⟩
    ⟨2690800,3226172,3439452,3439480,3439471,3226289,3439480,19206,2807⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg945 : Path ⟨2690800,3226172,3439452,3439480,3439471,3226289,3439480,19206,2807⟩
    ⟨2693600,3229564,3443046,3443050,3443041,3229523,3443046,19223,2810⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg946 : Path ⟨2693600,3229564,3443046,3443050,3443041,3229523,3443046,19223,2810⟩
    ⟨2696400,3232802,3446673,3446695,3446674,3232801,3232802,19243,2814⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg947 : Path ⟨2696400,3232802,3446673,3446695,3446674,3232801,3232802,19243,2814⟩
    ⟨2699200,3236228,3450222,3450225,3450223,3236222,3236228,19263,2817⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg948 : Path ⟨2699200,3236228,3450222,3450225,3450223,3236222,3236228,19263,2817⟩
    ⟨2702000,3239674,3453756,3453760,3453751,3239632,3453756,19288,2818⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg949 : Path ⟨2702000,3239674,3453756,3453760,3453751,3239632,3453756,19288,2818⟩
    ⟨2704800,3242936,3457386,3457390,3457377,3242833,3457390,19307,2822⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg950 : Path ⟨2704800,3242936,3457386,3457390,3457377,3242833,3457390,19307,2822⟩
    ⟨2707600,3246172,3460992,3461050,3461017,3246133,3461050,19326,2825⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg951 : Path ⟨2707600,3246172,3460992,3461050,3461017,3246133,3461050,19326,2825⟩
    ⟨2710400,3249506,3464598,3464640,3464601,3249389,3249506,19343,2828⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg952 : Path ⟨2710400,3249506,3464598,3464640,3464601,3249389,3249506,19343,2828⟩
    ⟨2713200,3252818,3468204,3468225,3468206,3252799,3468225,19362,2831⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg953 : Path ⟨2713200,3252818,3468204,3468225,3468206,3252799,3468225,19362,2831⟩
    ⟨2716000,3256178,3471804,3471810,3471797,3256187,3471810,19374,2831⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg954 : Path ⟨2716000,3256178,3471804,3471810,3471797,3256187,3471810,19374,2831⟩
    ⟨2718800,3259588,3475356,3475400,3475367,3259553,3259588,19387,2835⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg955 : Path ⟨2718800,3259588,3475356,3475400,3475367,3259553,3259588,19387,2835⟩
    ⟨2721600,3262906,3478953,3479005,3478937,3262853,3262906,19408,2836⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg956 : Path ⟨2721600,3262906,3478953,3479005,3478937,3262853,3262906,19408,2836⟩
    ⟨2724400,3266308,3482508,3482550,3482486,3266329,3482550,19429,2838⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg957 : Path ⟨2724400,3266308,3482508,3482550,3482486,3266329,3482550,19429,2838⟩
    ⟨2727200,3269618,3486111,3486150,3486112,3269563,3486111,19449,2841⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg958 : Path ⟨2727200,3269618,3486111,3486150,3486112,3269563,3486111,19449,2841⟩
    ⟨2730000,3273014,3489684,3489725,3489696,3272918,3489725,19463,2847⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg959 : Path ⟨2730000,3273014,3489684,3489725,3489696,3272918,3489725,19463,2847⟩
    ⟨2732800,3276442,3493233,3493235,3493231,3276361,3276442,19491,2853⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg960 : Path ⟨2732800,3276442,3493233,3493235,3493231,3276361,3276442,19491,2853⟩
    ⟨2735600,3279742,3496824,3496870,3496829,3279727,3279742,19507,2854⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg961 : Path ⟨2735600,3279742,3496824,3496870,3496829,3279727,3279742,19507,2854⟩
    ⟨2738400,3283066,3500424,3500425,3500413,3283027,3500425,19533,2857⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg962 : Path ⟨2738400,3283066,3500424,3500425,3500413,3283027,3500425,19533,2857⟩
    ⟨2741200,3286408,3504006,3504030,3503969,3286393,3504030,19554,2858⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg963 : Path ⟨2741200,3286408,3504006,3504030,3503969,3286393,3504030,19554,2858⟩
    ⟨2744000,3289798,3507549,3507610,3507546,3289759,3507549,19575,2860⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg964 : Path ⟨2744000,3289798,3507549,3507610,3507546,3289759,3507549,19575,2860⟩
    ⟨2746800,3293176,3511131,3511155,3511144,3293147,3511131,19594,2863⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg965 : Path ⟨2746800,3293176,3511131,3511155,3511144,3293147,3511131,19594,2863⟩
    ⟨2749600,3296516,3514722,3514745,3514728,3296546,3296516,19611,2864⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg966 : Path ⟨2749600,3296516,3514722,3514745,3514728,3296546,3296516,19611,2864⟩
    ⟨2752400,3299942,3518271,3518295,3518284,3299659,3299942,19636,2865⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg967 : Path ⟨2752400,3299942,3518271,3518295,3518284,3299659,3299942,19636,2865⟩
    ⟨2755200,3303298,3521859,3521870,3521861,3303278,3303298,19651,2868⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg968 : Path ⟨2755200,3303298,3521859,3521870,3521861,3303278,3303298,19651,2868⟩
    ⟨2758000,3306554,3525474,3525520,3525466,3306523,3525520,19670,2872⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg969 : Path ⟨2758000,3306554,3525474,3525520,3525466,3306523,3525520,19670,2872⟩
    ⟨2760800,3309868,3529077,3529110,3529078,3309823,3529077,19690,2876⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg970 : Path ⟨2760800,3309868,3529077,3529110,3529078,3309823,3529077,19690,2876⟩
    ⟨2763600,3313204,3532647,3532725,3532662,3313189,3313204,19709,2877⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg971 : Path ⟨2763600,3313204,3532647,3532725,3532662,3313189,3313204,19709,2877⟩
    ⟨2766400,3316574,3536244,3536285,3536239,3316489,3536285,19728,2880⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg972 : Path ⟨2766400,3316574,3536244,3536285,3536239,3316489,3536285,19728,2880⟩
    ⟨2769200,3319886,3539853,3539855,3539844,3319888,3319886,19749,2882⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg973 : Path ⟨2769200,3319886,3539853,3539855,3539844,3319888,3319886,19749,2882⟩
    ⟨2772000,3323252,3543414,3543450,3543421,3323221,3323252,19769,2883⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg974 : Path ⟨2772000,3323252,3543414,3543450,3543421,3323221,3323252,19769,2883⟩
    ⟨2774800,3326614,3546996,3547035,3546991,3326543,3326614,19787,2886⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg975 : Path ⟨2774800,3326614,3546996,3547035,3546991,3326543,3326614,19787,2886⟩
    ⟨2777600,3329918,3550584,3550645,3550596,3329887,3550645,19807,2886⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg976 : Path ⟨2777600,3329918,3550584,3550645,3550596,3329887,3550645,19807,2886⟩
    ⟨2780400,3333332,3554157,3554180,3554152,3333319,3333332,19826,2889⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg977 : Path ⟨2780400,3333332,3554157,3554180,3554152,3333319,3333332,19826,2889⟩
    ⟨2783200,3336694,3557682,3557835,3557687,3336652,3336694,19848,2890⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg978 : Path ⟨2783200,3336694,3557682,3557835,3557687,3336652,3336694,19848,2890⟩
    ⟨2786000,3339998,3561291,3561395,3561292,3340007,3339998,19874,2896⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg979 : Path ⟨2786000,3339998,3561291,3561395,3561292,3340007,3339998,19874,2896⟩
    ⟨2788800,3343372,3564849,3564965,3564848,3343384,3343372,19897,2900⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg980 : Path ⟨2788800,3343372,3564849,3564965,3564848,3343384,3343372,19897,2900⟩
    ⟨2791600,3346766,3568446,3568490,3568439,3346673,3568490,19918,2903⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg981 : Path ⟨2791600,3346766,3568446,3568490,3568439,3346673,3568490,19918,2903⟩
    ⟨2794400,3350162,3572016,3572040,3572009,3350072,3350162,19937,2906⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg982 : Path ⟨2794400,3350162,3572016,3572040,3572009,3350072,3350162,19937,2906⟩
    ⟨2797200,3353438,3575604,3575670,3575593,3353416,3575670,19962,2909⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg983 : Path ⟨2797200,3353438,3575604,3575670,3575593,3353416,3575670,19962,2909⟩
    ⟨2800000,3356846,3579159,3579235,3579163,3356804,3356846,19980,2909⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg984 : Path ⟨2800000,3356846,3579159,3579235,3579163,3356804,3356846,19980,2909⟩
    ⟨2802800,3360172,3582762,3582790,3582789,3360137,3360172,20001,2914⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg985 : Path ⟨2802800,3360172,3582762,3582790,3582789,3360137,3360172,20001,2914⟩
    ⟨2805600,3363476,3586374,3586410,3586387,3363448,3363476,20019,2919⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg986 : Path ⟨2805600,3363476,3586374,3586410,3586387,3363448,3363476,20019,2919⟩
    ⟨2808400,3366926,3589917,3589920,3589901,3366913,3366926,20041,2919⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg987 : Path ⟨2808400,3366926,3589917,3589920,3589901,3366913,3366926,20041,2919⟩
    ⟨2811200,3370274,3593466,3593540,3593492,3370147,3593466,20064,2921⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg988 : Path ⟨2811200,3370274,3593466,3593540,3593492,3370147,3593466,20064,2921⟩
    ⟨2814000,3373658,3597039,3597110,3597027,3373634,3373658,20084,2924⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg989 : Path ⟨2814000,3373658,3597039,3597110,3597027,3373634,3373658,20084,2924⟩
    ⟨2816800,3377026,3600627,3600665,3600611,3377011,3377026,20102,2927⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg990 : Path ⟨2816800,3377026,3600627,3600665,3600611,3377011,3377026,20102,2927⟩
    ⟨2819600,3380492,3604161,3604175,3604174,3380432,3380492,20123,2933⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg991 : Path ⟨2819600,3380492,3604161,3604175,3604174,3380432,3380492,20123,2933⟩
    ⟨2822400,3383864,3607713,3607780,3607709,3383831,3383864,20144,2935⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg992 : Path ⟨2822400,3383864,3607713,3607780,3607709,3383831,3383864,20144,2935⟩
    ⟨2825200,3387166,3611283,3611425,3611258,3387131,3387166,20169,2942⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg993 : Path ⟨2825200,3387166,3611283,3611425,3611258,3387131,3387166,20169,2942⟩
    ⟨2828000,3390508,3614907,3614955,3614912,3390431,3614907,20187,2945⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg994 : Path ⟨2828000,3390508,3614907,3614955,3614912,3390431,3614907,20187,2945⟩
    ⟨2830800,3393758,3618528,3618585,3618524,3393731,3618585,20207,2950⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg995 : Path ⟨2830800,3393758,3618528,3618585,3618524,3393731,3618585,20207,2950⟩
    ⟨2833600,3397208,3622086,3622090,3622073,3397207,3622090,20228,2953⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg996 : Path ⟨2833600,3397208,3622086,3622090,3622073,3397207,3622090,20228,2953⟩
    ⟨2836400,3400604,3625629,3625680,3625636,3400573,3625636,20247,2957⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg997 : Path ⟨2836400,3400604,3625629,3625680,3625636,3400573,3625636,20247,2957⟩
    ⟨2839200,3403906,3629229,3629290,3629213,3403829,3403906,20269,2960⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg998 : Path ⟨2839200,3403906,3629229,3629290,3629213,3403829,3403906,20269,2960⟩
    ⟨2842000,3407324,3632799,3632795,3632804,3407338,3407324,20289,2962⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg999 : Path ⟨2842000,3407324,3632799,3632795,3632804,3407338,3407324,20289,2962⟩
    ⟨2844800,3410716,3636348,3636360,3636346,3410671,3410716,20316,2966⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1000 : Path ⟨2844800,3410716,3636348,3636360,3636346,3410671,3410716,20316,2966⟩
    ⟨2847600,3414064,3639936,3639950,3639916,3414037,3639950,20332,2967⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1001 : Path ⟨2847600,3414064,3639936,3639950,3639916,3414037,3639950,20332,2967⟩
    ⟨2850400,3417388,3643533,3643545,3643514,3417403,3417388,20350,2969⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1002 : Path ⟨2850400,3417388,3643533,3643545,3643514,3417403,3417388,20350,2969⟩
    ⟨2853200,3420812,3647076,3647090,3647063,3420868,3420812,20371,2972⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1003 : Path ⟨2853200,3420812,3647076,3647090,3647063,3420868,3420812,20371,2972⟩
    ⟨2856000,3424154,3650664,3650675,3650668,3424069,3650675,20393,2973⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1004 : Path ⟨2856000,3424154,3650664,3650675,3650668,3424069,3650675,20393,2973⟩
    ⟨2858800,3427504,3654219,3654265,3654224,3427523,3427504,20418,2977⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1005 : Path ⟨2858800,3427504,3654219,3654265,3654224,3427523,3427504,20418,2977⟩
    ⟨2861600,3430858,3657813,3657830,3657787,3430823,3657813,20440,2979⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1006 : Path ⟨2861600,3430858,3657813,3657830,3657787,3430823,3657813,20440,2979⟩
    ⟨2864400,3434218,3661401,3661430,3661399,3434101,3434218,20453,2981⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1007 : Path ⟨2864400,3434218,3661401,3661430,3661399,3434101,3434218,20453,2981⟩
    ⟨2867200,3437528,3664986,3665045,3664997,3437621,3665045,20469,2983⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1008 : Path ⟨2867200,3437528,3664986,3665045,3664997,3437621,3665045,20469,2983⟩
    ⟨2870000,3440942,3668559,3668580,3668546,3440921,3668559,20490,2985⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1009 : Path ⟨2870000,3440942,3668559,3668580,3668546,3440921,3668559,20490,2985⟩
    ⟨2872800,3444344,3672114,3672150,3672109,3444353,3672150,20509,2987⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1010 : Path ⟨2872800,3444344,3672114,3672150,3672109,3444353,3672150,20509,2987⟩
    ⟨2875600,3447712,3675678,3675715,3675658,3447796,3447712,20532,2991⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1011 : Path ⟨2875600,3447712,3675678,3675715,3675658,3447796,3447712,20532,2991⟩
    ⟨2878400,3450982,3679311,3679315,3679319,3450997,3450982,20551,2996⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1012 : Path ⟨2878400,3450982,3679311,3679315,3679319,3450997,3450982,20551,2996⟩
    ⟨2881200,3454306,3682893,3682950,3682903,3454264,3454306,20567,2996⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1013 : Path ⟨2881200,3454306,3682893,3682950,3682903,3454264,3454306,20567,2996⟩
    ⟨2884000,3457634,3686481,3686565,3686487,3457553,3457634,20587,3000⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1014 : Path ⟨2884000,3457634,3686481,3686565,3686487,3457553,3457634,20587,3000⟩
    ⟨2886800,3460994,3690072,3690110,3690071,3461018,3460994,20606,3001⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1015 : Path ⟨2886800,3460994,3690072,3690110,3690071,3461018,3460994,20606,3001⟩
    ⟨2889600,3464308,3693681,3693715,3693683,3464197,3464308,20625,3003⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1016 : Path ⟨2889600,3464308,3693681,3693715,3693683,3464197,3464308,20625,3003⟩
    ⟨2892400,3467642,3697272,3697310,3697281,3467629,3697310,20640,3004⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1017 : Path ⟨2892400,3467642,3697272,3697310,3697281,3467629,3697310,20640,3004⟩
    ⟨2895200,3470974,3700866,3700880,3700879,3471017,3470974,20660,3007⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1018 : Path ⟨2895200,3470974,3700866,3700880,3700879,3471017,3470974,20660,3007⟩
    ⟨2898000,3474316,3704454,3704475,3704442,3474251,3704475,20684,3010⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1019 : Path ⟨2898000,3474316,3704454,3704475,3704442,3474251,3704475,20684,3010⟩
    ⟨2900800,3477766,3707982,3708000,3707984,3477683,3708000,20707,3018⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1020 : Path ⟨2900800,3477766,3707982,3708000,3707984,3477683,3708000,20707,3018⟩
    ⟨2903600,3481118,3711546,3711600,3711533,3481027,3481118,20731,3025⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1021 : Path ⟨2903600,3481118,3711546,3711600,3711533,3481027,3481118,20731,3025⟩
    ⟨2906400,3484546,3715098,3715165,3715061,3484613,3715165,20745,3026⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1022 : Path ⟨2906400,3484546,3715098,3715165,3715061,3484613,3715165,20745,3026⟩
    ⟨2909200,3487868,3718707,3718735,3718687,3487891,3487868,20764,3030⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1023 : Path ⟨2909200,3487868,3718707,3718735,3718687,3487891,3487868,20764,3030⟩
    ⟨2912000,3491224,3722277,3722305,3722299,3491191,3491224,20786,3033⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1024 : Path ⟨2912000,3491224,3722277,3722305,3722299,3491191,3491224,20786,3033⟩
    ⟨2914800,3494678,3725823,3725845,3725827,3494623,3494678,20805,3037⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1025 : Path ⟨2914800,3494678,3725823,3725845,3725827,3494623,3494678,20805,3037⟩
    ⟨2917600,3498002,3729396,3729495,3729362,3497989,3498002,20824,3038⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1026 : Path ⟨2917600,3498002,3729396,3729495,3729362,3497989,3498002,20824,3038⟩
    ⟨2920400,3501328,3732993,3733085,3733009,3501311,3501328,20838,3041⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1027 : Path ⟨2920400,3501328,3732993,3733085,3733009,3501311,3501328,20838,3041⟩
    ⟨2923200,3504686,3736584,3736655,3736579,3504644,3736655,20859,3044⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1028 : Path ⟨2923200,3504686,3736584,3736655,3736579,3504644,3736655,20859,3044⟩
    ⟨2926000,3508042,3740166,3740205,3740156,3507977,3508042,20885,3050⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1029 : Path ⟨2926000,3508042,3740166,3740205,3740156,3507977,3508042,20885,3050⟩
    ⟨2928800,3511348,3743757,3743815,3743768,3511387,3511348,20901,3053⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1030 : Path ⟨2928800,3511348,3743757,3743815,3743768,3511387,3511348,20901,3053⟩
    ⟨2931600,3514696,3747366,3747380,3747359,3514654,3747380,20920,3055⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1031 : Path ⟨2931600,3514696,3747366,3747380,3747359,3514654,3747380,20920,3055⟩
    ⟨2934400,3518056,3750927,3750965,3750943,3518009,3518056,20940,3057⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1032 : Path ⟨2934400,3518056,3750927,3750965,3750943,3518009,3518056,20940,3057⟩
    ⟨2937200,3521494,3754488,3754480,3754492,3521507,3754488,20961,3065⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1033 : Path ⟨2937200,3521494,3754488,3754480,3754492,3521507,3754488,20961,3065⟩
    ⟨2940000,3524876,3758037,3758095,3758041,3524741,3524876,20982,3067⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1034 : Path ⟨2940000,3524876,3758037,3758095,3758041,3524741,3524876,20982,3067⟩
    ⟨2942800,3528212,3761643,3761655,3761639,3528184,3528212,20999,3072⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1035 : Path ⟨2942800,3528212,3761643,3761655,3761639,3528184,3528212,20999,3072⟩
    ⟨2945600,3531554,3765231,3765245,3765244,3531506,3531554,21018,3076⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1036 : Path ⟨2945600,3531554,3765231,3765245,3765244,3531506,3531554,21018,3076⟩
    ⟨2948400,3534904,3768777,3768860,3768772,3534872,3534904,21044,3082⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1037 : Path ⟨2948400,3534904,3768777,3768860,3768772,3534872,3534904,21044,3082⟩
    ⟨2951200,3538342,3772323,3772385,3772321,3538414,3538342,21064,3086⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1038 : Path ⟨2951200,3538342,3772323,3772385,3772321,3538414,3538342,21064,3086⟩
    ⟨2954000,3541684,3775941,3775960,3775947,3541549,3775941,21079,3089⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1039 : Path ⟨2954000,3541684,3775941,3775960,3775947,3541549,3775941,21079,3089⟩
    ⟨2956800,3545012,3779532,3779540,3779538,3545014,3779540,21098,3091⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1040 : Path ⟨2956800,3545012,3779532,3779540,3779538,3545014,3779540,21098,3091⟩
    ⟨2959600,3548348,3783108,3783135,3783101,3548347,3548348,21123,3095⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1041 : Path ⟨2959600,3548348,3783108,3783135,3783101,3548347,3548348,21123,3095⟩
    ⟨2962400,3551624,3786717,3786750,3786734,3551581,3786734,21145,3100⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1042 : Path ⟨2962400,3551624,3786717,3786750,3786734,3551581,3786734,21145,3100⟩
    ⟨2965200,3554948,3790287,3790375,3790311,3554903,3554948,21165,3105⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1043 : Path ⟨2965200,3554948,3790287,3790375,3790311,3554903,3554948,21165,3105⟩
    ⟨2968000,3558286,3793878,3793980,3793867,3558313,3793980,21182,3108⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1044 : Path ⟨2968000,3558286,3793878,3793980,3793867,3558313,3793980,21182,3108⟩
    ⟨2970800,3561682,3797454,3797550,3797472,3561613,3797550,21196,3110⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1045 : Path ⟨2970800,3561682,3797454,3797550,3797472,3561613,3797550,21196,3110⟩
    ⟨2973600,3565052,3801027,3801140,3801021,3564979,3565052,21214,3113⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1046 : Path ⟨2973600,3565052,3801027,3801140,3801021,3564979,3565052,21214,3113⟩
    ⟨2976400,3568442,3804609,3804685,3804626,3568444,3568442,21228,3113⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1047 : Path ⟨2976400,3568442,3804609,3804685,3804626,3568444,3568442,21228,3113⟩
    ⟨2979200,3571822,3808212,3808220,3808217,3571898,3571822,21242,3115⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1048 : Path ⟨2979200,3571822,3808212,3808220,3808217,3571898,3571822,21242,3115⟩
    ⟨2982000,3575132,3811809,3811845,3811801,3575077,3575132,21264,3118⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1049 : Path ⟨2982000,3575132,3811809,3811845,3811801,3575077,3575132,21264,3118⟩
    ⟨2984800,3578474,3815352,3815450,3815357,3578531,3815450,21290,3120⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1050 : Path ⟨2984800,3578474,3815352,3815450,3815357,3578531,3815450,21290,3120⟩
    ⟨2987600,3581794,3818979,3819000,3818983,3581798,3818983,21310,3124⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1051 : Path ⟨2987600,3581794,3818979,3819000,3818983,3581798,3818983,21310,3124⟩
    ⟨2990400,3585136,3822567,3822590,3822553,3585131,3585136,21330,3127⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1052 : Path ⟨2990400,3585136,3822567,3822590,3822553,3585131,3585136,21330,3127⟩
    ⟨2993200,3588454,3826143,3826245,3826144,3588442,3588454,21346,3129⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1053 : Path ⟨2993200,3588454,3826143,3826245,3826144,3588442,3588454,21346,3129⟩
    ⟨2996000,3591772,3829767,3829800,3829784,3591709,3829784,21364,3132⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1054 : Path ⟨2996000,3591772,3829767,3829800,3829784,3591709,3829784,21364,3132⟩
    ⟨2998800,3595108,3833358,3833400,3833389,3594943,3833400,21381,3135⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1055 : Path ⟨2998800,3595108,3833358,3833400,3833389,3594943,3833400,21381,3135⟩
    ⟨3001600,3598528,3836904,3836950,3836896,3598397,3836950,21406,3139⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1056 : Path ⟨3001600,3598528,3836904,3836950,3836896,3598397,3836950,21406,3139⟩
    ⟨3004400,3601964,3840441,3840485,3840424,3601961,3601964,21428,3141⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1057 : Path ⟨3004400,3601964,3840441,3840485,3840424,3601961,3601964,21428,3141⟩
    ⟨3007200,3605366,3844014,3844035,3844001,3605239,3844035,21447,3143⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1058 : Path ⟨3007200,3605366,3844014,3844035,3844001,3605239,3844035,21447,3143⟩
    ⟨3010000,3608686,3847596,3847620,3847592,3608671,3847620,21471,3147⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1059 : Path ⟨3010000,3608686,3847596,3847620,3847592,3608671,3847620,21471,3147⟩
    ⟨3012800,3611974,3851202,3851240,3851183,3611938,3851202,21492,3150⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1060 : Path ⟨3012800,3611974,3851202,3851240,3851183,3611938,3851202,21492,3150⟩
    ⟨3015600,3615356,3854763,3854800,3854753,3615293,3615356,21517,3153⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1061 : Path ⟨3015600,3615356,3854763,3854800,3854753,3615293,3615356,21517,3153⟩
    ⟨3018400,3618646,3858357,3858435,3858372,3618626,3618646,21533,3154⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1062 : Path ⟨3018400,3618646,3858357,3858435,3858372,3618626,3618646,21533,3154⟩
    ⟨3021200,3622064,3861894,3861970,3861886,3622069,3622064,21563,3158⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1063 : Path ⟨3021200,3622064,3861894,3861970,3861886,3622069,3622064,21563,3158⟩
    ⟨3024000,3625364,3865494,3865595,3865512,3625336,3625364,21579,3160⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1064 : Path ⟨3024000,3625364,3865494,3865595,3865512,3625336,3625364,21579,3160⟩
    ⟨3026800,3628684,3869127,3869145,3869131,3628669,3628684,21596,3160⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1065 : Path ⟨3026800,3628684,3869127,3869145,3869131,3628669,3628684,21596,3160⟩
    ⟨3029600,3631976,3872712,3872765,3872764,3631903,3631976,21618,3164⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1066 : Path ⟨3029600,3631976,3872712,3872765,3872764,3631903,3631976,21618,3164⟩
    ⟨3032400,3635344,3876336,3876340,3876327,3635269,3876340,21629,3167⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1067 : Path ⟨3032400,3635344,3876336,3876340,3876327,3635269,3876340,21629,3167⟩
    ⟨3035200,3638618,3879909,3880015,3879911,3638569,3638618,21649,3168⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1068 : Path ⟨3035200,3638618,3879909,3880015,3879911,3638569,3638618,21649,3168⟩
    ⟨3038000,3641962,3883494,3883605,3883509,3641957,3641962,21667,3169⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1069 : Path ⟨3038000,3641962,3883494,3883605,3883509,3641957,3641962,21667,3169⟩
    ⟨3040800,3645296,3887094,3887170,3887086,3645191,3887170,21693,3171⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1070 : Path ⟨3040800,3645296,3887094,3887170,3887086,3645191,3887170,21693,3171⟩
    ⟨3043600,3648598,3890694,3890785,3890677,3648634,3648598,21709,3174⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1071 : Path ⟨3043600,3648598,3890694,3890785,3890677,3648634,3648598,21709,3174⟩
    ⟨3046400,3651968,3894279,3894330,3894282,3651923,3894282,21730,3176⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1072 : Path ⟨3046400,3651968,3894279,3894330,3894282,3651923,3894282,21730,3176⟩
    ⟨3049200,3655306,3897846,3897930,3897838,3655322,3897930,21754,3177⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1073 : Path ⟨3049200,3655306,3897846,3897930,3897838,3655322,3897930,21754,3177⟩
    ⟨3052000,3658654,3901446,3901485,3901436,3658589,3658654,21777,3180⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1074 : Path ⟨3052000,3658654,3901446,3901485,3901436,3658589,3658654,21777,3180⟩
    ⟨3054800,3661942,3905061,3905100,3905048,3661867,3905061,21794,3182⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1075 : Path ⟨3054800,3661942,3905061,3905100,3905048,3661867,3905061,21794,3182⟩
    ⟨3057600,3665224,3908628,3908715,3908653,3665233,3665224,21824,3186⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1076 : Path ⟨3057600,3665224,3908628,3908715,3908653,3665233,3665224,21824,3186⟩
    ⟨3060400,3668606,3912204,3912275,3912209,3668533,3912275,21848,3191⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1077 : Path ⟨3060400,3668606,3912204,3912275,3912209,3668533,3912275,21848,3191⟩
    ⟨3063200,3672008,3915783,3915785,3915779,3671833,3672008,21872,3193⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1078 : Path ⟨3063200,3672008,3915783,3915785,3915779,3671833,3672008,21872,3193⟩
    ⟨3066000,3675376,3919338,3919375,3919321,3675397,3919375,21893,3195⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1079 : Path ⟨3066000,3675376,3919338,3919375,3919321,3675397,3919375,21893,3195⟩
    ⟨3068800,3678718,3922926,3922950,3922898,3678719,3922950,21915,3199⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1080 : Path ⟨3068800,3678718,3922926,3922950,3922898,3678719,3922950,21915,3199⟩
    ⟨3071600,3682066,3926508,3926520,3926517,3681931,3682066,21939,3205⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1081 : Path ⟨3071600,3682066,3926508,3926520,3926517,3681931,3682066,21939,3205⟩
    ⟨3074400,3685394,3930078,3930175,3930052,3685363,3930175,21955,3208⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1082 : Path ⟨3074400,3685394,3930078,3930175,3930052,3685363,3930175,21955,3208⟩
    ⟨3077200,3688736,3933696,3933705,3933692,3688729,3688736,21974,3210⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1083 : Path ⟨3077200,3688736,3933696,3933705,3933692,3688729,3688736,21974,3210⟩
    ⟨3080000,3692104,3937242,3937310,3937269,3692117,3692104,21991,3211⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1084 : Path ⟨3080000,3692104,3937242,3937310,3937269,3692117,3692104,21991,3211⟩
    ⟨3082800,3695476,3940836,3940860,3940853,3695483,3940860,22011,3213⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1085 : Path ⟨3082800,3695476,3940836,3940860,3940853,3695483,3940860,22011,3213⟩
    ⟨3085600,3698812,3944442,3944445,3944437,3698827,3698812,22026,3213⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1086 : Path ⟨3085600,3698812,3944442,3944445,3944437,3698827,3698812,22026,3213⟩
    ⟨3088400,3702124,3948027,3948100,3948028,3702116,3948027,22043,3217⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1087 : Path ⟨3088400,3702124,3948027,3948100,3948028,3702116,3948027,22043,3217⟩
    ⟨3091200,3705496,3951609,3951640,3951577,3705449,3705496,22068,3219⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1088 : Path ⟨3091200,3705496,3951609,3951640,3951577,3705449,3705496,22068,3219⟩
    ⟨3094000,3708808,3955194,3955235,3955196,3708826,3955235,22089,3222⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1089 : Path ⟨3094000,3708808,3955194,3955235,3955196,3708826,3955235,22089,3222⟩
    ⟨3096800,3712054,3958824,3958870,3958829,3712049,3712054,22107,3226⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1090 : Path ⟨3096800,3712054,3958824,3958870,3958829,3712049,3712054,22107,3226⟩
    ⟨3099600,3715436,3962403,3962410,3962392,3715382,3715436,22135,3227⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1091 : Path ⟨3099600,3715436,3962403,3962410,3962392,3715382,3715436,22135,3227⟩
    ⟨3102400,3718742,3965982,3966055,3965983,3718627,3718742,22154,3231⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1092 : Path ⟨3102400,3718742,3965982,3966055,3965983,3718627,3718742,22154,3231⟩
    ⟨3105200,3722084,3969558,3969600,3969567,3721927,3722084,22185,3236⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1093 : Path ⟨3105200,3722084,3969558,3969600,3969567,3721927,3722084,22185,3236⟩
    ⟨3108000,3725378,3973158,3973255,3973123,3725359,3973255,22199,3236⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1094 : Path ⟨3108000,3725378,3973158,3973255,3973123,3725359,3973255,22199,3236⟩
    ⟨3110800,3728752,3976719,3976855,3976714,3728659,3728752,22217,3240⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1095 : Path ⟨3110800,3728752,3976719,3976855,3976714,3728659,3728752,22217,3240⟩
    ⟨3113600,3732026,3980346,3980460,3980333,3732014,3732026,22236,3242⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1096 : Path ⟨3113600,3732026,3980346,3980460,3980333,3732014,3732026,22236,3242⟩
    ⟨3116400,3735358,3983943,3984065,3983917,3735314,3735358,22251,3243⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1097 : Path ⟨3116400,3735358,3983943,3984065,3983917,3735314,3735358,22251,3243⟩
    ⟨3119200,3738716,3987558,3987585,3987557,3738691,3738716,22269,3245⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1098 : Path ⟨3119200,3738716,3987558,3987585,3987557,3738691,3738716,22269,3245⟩
    ⟨3122000,3742052,3991158,3991160,3991162,3742013,3991158,22287,3247⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1099 : Path ⟨3122000,3742052,3991158,3991160,3991162,3742013,3991158,22287,3247⟩
    ⟨3124800,3745354,3994752,3994770,3994753,3745291,3994770,22308,3250⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1100 : Path ⟨3124800,3745354,3994752,3994770,3994753,3745291,3994770,22308,3250⟩
    ⟨3127600,3748678,3998328,3998360,3998323,3748657,3998360,22336,3252⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1101 : Path ⟨3127600,3748678,3998328,3998360,3998323,3748657,3998360,22336,3252⟩
    ⟨3130400,3752026,4001922,4001950,4001949,3751781,3752026,22351,3253⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1102 : Path ⟨3130400,3752026,4001922,4001950,4001949,3751781,3752026,22351,3253⟩
    ⟨3133200,3755308,4005546,4005560,4005526,3755191,4005560,22372,3257⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1103 : Path ⟨3133200,3755308,4005546,4005560,4005526,3755191,4005560,22372,3257⟩
    ⟨3136000,3758638,4009137,4009140,4009138,3758612,3758638,22391,3261⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1104 : Path ⟨3136000,3758638,4009137,4009140,4009138,3758612,3758638,22391,3261⟩
    ⟨3138800,3761918,4012719,4012805,4012729,3761857,3761918,22410,3266⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1105 : Path ⟨3138800,3761918,4012719,4012805,4012729,3761857,3761918,22410,3266⟩
    ⟨3141600,3765332,4016298,4016300,4016299,3765289,4016300,22436,3270⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1106 : Path ⟨3141600,3765332,4016298,4016300,4016299,3765289,4016300,22436,3270⟩
    ⟨3144400,3768668,4019844,4019910,4019813,3768721,4019910,22465,3271⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1107 : Path ⟨3144400,3768668,4019844,4019910,4019813,3768721,4019910,22465,3271⟩
    ⟨3147200,3772066,4023393,4023500,4023376,3772043,4023393,22484,3273⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1108 : Path ⟨3147200,3772066,4023393,4023500,4023376,3772043,4023393,22484,3273⟩
    ⟨3150000,3775384,4026993,4027100,4026988,3775343,3775384,22500,3276⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1109 : Path ⟨3150000,3775384,4026993,4027100,4026988,3775343,3775384,22500,3276⟩
    ⟨3152800,3778798,4030563,4030645,4030544,3778742,3778798,22520,3279⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1110 : Path ⟨3152800,3778798,4030563,4030645,4030544,3778742,3778798,22520,3279⟩
    ⟨3155600,3782098,4034154,4034270,4034163,3782119,3782098,22534,3283⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1111 : Path ⟨3155600,3782098,4034154,4034270,4034163,3782119,3782098,22534,3283⟩
    ⟨3158400,3785492,4037748,4037815,4037747,3785507,4037815,22551,3286⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1112 : Path ⟨3158400,3785492,4037748,4037815,4037747,3785507,4037815,22551,3286⟩
    ⟨3161200,3788794,4041339,4041425,4041359,3788807,3788794,22570,3287⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1113 : Path ⟨3161200,3788794,4041339,4041425,4041359,3788807,3788794,22570,3287⟩
    ⟨3164000,3792148,4044921,4044990,4044922,3792151,4044921,22595,3291⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1114 : Path ⟨3164000,3792148,4044921,4044990,4044922,3792151,4044921,22595,3291⟩
    ⟨3166800,3795538,4048476,4048530,4048499,3795539,4048530,22621,3294⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1115 : Path ⟨3166800,3795538,4048476,4048530,4048499,3795539,4048530,22621,3294⟩
    ⟨3169600,3798866,4052067,4052125,4052076,3798817,3798866,22642,3297⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1116 : Path ⟨3169600,3798866,4052067,4052125,4052076,3798817,3798866,22642,3297⟩
    ⟨3172400,3802276,4055643,4055670,4055618,3802282,4055618,22659,3303⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1117 : Path ⟨3172400,3802276,4055643,4055670,4055618,3802282,4055618,22659,3303⟩
    ⟨3175200,3805654,4059228,4059235,4059237,3805549,4059235,22675,3303⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1118 : Path ⟨3175200,3805654,4059228,4059235,4059237,3805549,4059235,22675,3303⟩
    ⟨3178000,3809044,4062762,4062820,4062758,3809069,4062820,22698,3309⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1119 : Path ⟨3178000,3809044,4062762,4062820,4062758,3809069,4062820,22698,3309⟩
    ⟨3180800,3812402,4066359,4066385,4066349,3812281,3812402,22719,3312⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1120 : Path ⟨3180800,3812402,4066359,4066385,4066349,3812281,3812402,22719,3312⟩
    ⟨3183600,3815788,4069932,4069960,4069926,3815779,4069960,22732,3314⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1121 : Path ⟨3183600,3815788,4069932,4069960,4069926,3815779,4069960,22732,3314⟩
    ⟨3186400,3819056,4073553,4073605,4073552,3819013,3819056,22748,3316⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1122 : Path ⟨3186400,3819056,4073553,4073605,4073552,3819013,3819056,22748,3316⟩
    ⟨3189200,3822362,4077168,4077200,4077171,3822313,3822362,22763,3320⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1123 : Path ⟨3189200,3822362,4077168,4077200,4077171,3822313,3822362,22763,3320⟩
    ⟨3192000,3825712,4080732,4080840,4080748,3825613,4080840,22777,3323⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1124 : Path ⟨3192000,3825712,4080732,4080840,4080748,3825613,4080840,22777,3323⟩
    ⟨3194800,3829094,4084314,4084380,4084283,3829067,4084380,22802,3329⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1125 : Path ⟨3194800,3829094,4084314,4084380,4084283,3829067,4084380,22802,3329⟩
    ⟨3197600,3832526,4087872,4087910,4087867,3832477,4087872,22819,3331⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1126 : Path ⟨3197600,3832526,4087872,4087910,4087867,3832477,4087872,22819,3331⟩
    ⟨3200400,3835828,4091487,4091495,4091486,3835733,3835828,22838,3332⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1127 : Path ⟨3200400,3835828,4091487,4091495,4091486,3835733,3835828,22838,3332⟩
    ⟨3203200,3839182,4095063,4095085,4095049,3839176,3839182,22859,3336⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1128 : Path ⟨3203200,3839182,4095063,4095085,4095049,3839176,3839182,22859,3336⟩
    ⟨3206000,3842506,4098648,4098680,4098661,3842476,3842506,22879,3337⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1129 : Path ⟨3206000,3842506,4098648,4098680,4098661,3842476,3842506,22879,3337⟩
    ⟨3208800,3845848,4102239,4102245,4102238,3845831,3845848,22903,3342⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1130 : Path ⟨3208800,3845848,4102239,4102245,4102238,3845831,3845848,22903,3342⟩
    ⟨3211600,3849304,4105761,4105785,4105759,3849263,3849304,22925,3345⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1131 : Path ⟨3211600,3849304,4105761,4105785,4105759,3849263,3849304,22925,3345⟩
    ⟨3214400,3852626,4109343,4109425,4109329,3852607,3852626,22943,3350⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1132 : Path ⟨3214400,3852626,4109343,4109425,4109329,3852607,3852626,22943,3350⟩
    ⟨3217200,3856052,4112916,4112940,4112927,3855962,3856052,22961,3351⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1133 : Path ⟨3217200,3856052,4112916,4112940,4112927,3855962,3856052,22961,3351⟩
    ⟨3220000,3859354,4116507,4116555,4116504,3859328,3859354,22983,3354⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1134 : Path ⟨3220000,3859354,4116507,4116555,4116504,3859328,3859354,22983,3354⟩
    ⟨3222800,3862784,4120059,4120055,4120060,3862793,4120059,23007,3355⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1135 : Path ⟨3222800,3862784,4120059,4120055,4120060,3862793,4120059,23007,3355⟩
    ⟨3225600,3866152,4123593,4123700,4123602,3866137,3866152,23028,3362⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1136 : Path ⟨3225600,3866152,4123593,4123700,4123602,3866137,3866152,23028,3362⟩
    ⟨3228400,3869416,4127208,4127285,4127214,3869426,3869416,23056,3367⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1137 : Path ⟨3228400,3869416,4127208,4127285,4127214,3869426,3869416,23056,3367⟩
    ⟨3231200,3872696,4130826,4130910,4130812,3872693,3872696,23075,3370⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1138 : Path ⟨3231200,3872696,4130826,4130910,4130812,3872693,3872696,23075,3370⟩
    ⟨3234000,3875968,4134453,4134510,4134473,3875861,3875968,23094,3374⟩ :=
  part (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem seg1139 : Path ⟨3234000,3875968,4134453,4134510,4134473,3875861,3875968,23094,3374⟩
    third :=
  part (by decide +kernel) (by decide) (by decide)

theorem cycle_path : Path second third :=
  (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg776
    seg777)
    (Path.join seg778
    (Path.join seg779
    seg780)))
    (Path.join (Path.join seg781
    (Path.join seg782
    seg783))
    (Path.join seg784
    (Path.join seg785
    seg786))))
    (Path.join (Path.join (Path.join seg787
    seg788)
    (Path.join seg789
    (Path.join seg790
    seg791)))
    (Path.join (Path.join seg792
    (Path.join seg793
    seg794))
    (Path.join seg795
    (Path.join seg796
    seg797)))))
    (Path.join (Path.join (Path.join (Path.join seg798
    seg799)
    (Path.join seg800
    (Path.join seg801
    seg802)))
    (Path.join (Path.join seg803
    (Path.join seg804
    seg805))
    (Path.join seg806
    (Path.join seg807
    seg808))))
    (Path.join (Path.join (Path.join seg809
    (Path.join seg810
    seg811))
    (Path.join seg812
    (Path.join seg813
    seg814)))
    (Path.join (Path.join seg815
    (Path.join seg816
    seg817))
    (Path.join seg818
    (Path.join seg819
    seg820))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg821
    seg822)
    (Path.join seg823
    (Path.join seg824
    seg825)))
    (Path.join (Path.join seg826
    (Path.join seg827
    seg828))
    (Path.join seg829
    (Path.join seg830
    seg831))))
    (Path.join (Path.join (Path.join seg832
    (Path.join seg833
    seg834))
    (Path.join seg835
    (Path.join seg836
    seg837)))
    (Path.join (Path.join seg838
    (Path.join seg839
    seg840))
    (Path.join seg841
    (Path.join seg842
    seg843)))))
    (Path.join (Path.join (Path.join (Path.join seg844
    seg845)
    (Path.join seg846
    (Path.join seg847
    seg848)))
    (Path.join (Path.join seg849
    (Path.join seg850
    seg851))
    (Path.join seg852
    (Path.join seg853
    seg854))))
    (Path.join (Path.join (Path.join seg855
    (Path.join seg856
    seg857))
    (Path.join seg858
    (Path.join seg859
    seg860)))
    (Path.join (Path.join seg861
    (Path.join seg862
    seg863))
    (Path.join seg864
    (Path.join seg865
    seg866)))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg867
    seg868)
    (Path.join seg869
    (Path.join seg870
    seg871)))
    (Path.join (Path.join seg872
    (Path.join seg873
    seg874))
    (Path.join seg875
    (Path.join seg876
    seg877))))
    (Path.join (Path.join (Path.join seg878
    seg879)
    (Path.join seg880
    (Path.join seg881
    seg882)))
    (Path.join (Path.join seg883
    (Path.join seg884
    seg885))
    (Path.join seg886
    (Path.join seg887
    seg888)))))
    (Path.join (Path.join (Path.join (Path.join seg889
    seg890)
    (Path.join seg891
    (Path.join seg892
    seg893)))
    (Path.join (Path.join seg894
    (Path.join seg895
    seg896))
    (Path.join seg897
    (Path.join seg898
    seg899))))
    (Path.join (Path.join (Path.join seg900
    (Path.join seg901
    seg902))
    (Path.join seg903
    (Path.join seg904
    seg905)))
    (Path.join (Path.join seg906
    (Path.join seg907
    seg908))
    (Path.join seg909
    (Path.join seg910
    seg911))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg912
    seg913)
    (Path.join seg914
    (Path.join seg915
    seg916)))
    (Path.join (Path.join seg917
    (Path.join seg918
    seg919))
    (Path.join seg920
    (Path.join seg921
    seg922))))
    (Path.join (Path.join (Path.join seg923
    (Path.join seg924
    seg925))
    (Path.join seg926
    (Path.join seg927
    seg928)))
    (Path.join (Path.join seg929
    (Path.join seg930
    seg931))
    (Path.join seg932
    (Path.join seg933
    seg934)))))
    (Path.join (Path.join (Path.join (Path.join seg935
    seg936)
    (Path.join seg937
    (Path.join seg938
    seg939)))
    (Path.join (Path.join seg940
    (Path.join seg941
    seg942))
    (Path.join seg943
    (Path.join seg944
    seg945))))
    (Path.join (Path.join (Path.join seg946
    (Path.join seg947
    seg948))
    (Path.join seg949
    (Path.join seg950
    seg951)))
    (Path.join (Path.join seg952
    (Path.join seg953
    seg954))
    (Path.join seg955
    (Path.join seg956
    seg957))))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg958
    seg959)
    (Path.join seg960
    (Path.join seg961
    seg962)))
    (Path.join (Path.join seg963
    (Path.join seg964
    seg965))
    (Path.join seg966
    (Path.join seg967
    seg968))))
    (Path.join (Path.join (Path.join seg969
    seg970)
    (Path.join seg971
    (Path.join seg972
    seg973)))
    (Path.join (Path.join seg974
    (Path.join seg975
    seg976))
    (Path.join seg977
    (Path.join seg978
    seg979)))))
    (Path.join (Path.join (Path.join (Path.join seg980
    seg981)
    (Path.join seg982
    (Path.join seg983
    seg984)))
    (Path.join (Path.join seg985
    (Path.join seg986
    seg987))
    (Path.join seg988
    (Path.join seg989
    seg990))))
    (Path.join (Path.join (Path.join seg991
    (Path.join seg992
    seg993))
    (Path.join seg994
    (Path.join seg995
    seg996)))
    (Path.join (Path.join seg997
    (Path.join seg998
    seg999))
    (Path.join seg1000
    (Path.join seg1001
    seg1002))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg1003
    seg1004)
    (Path.join seg1005
    (Path.join seg1006
    seg1007)))
    (Path.join (Path.join seg1008
    (Path.join seg1009
    seg1010))
    (Path.join seg1011
    (Path.join seg1012
    seg1013))))
    (Path.join (Path.join (Path.join seg1014
    (Path.join seg1015
    seg1016))
    (Path.join seg1017
    (Path.join seg1018
    seg1019)))
    (Path.join (Path.join seg1020
    (Path.join seg1021
    seg1022))
    (Path.join seg1023
    (Path.join seg1024
    seg1025)))))
    (Path.join (Path.join (Path.join (Path.join seg1026
    seg1027)
    (Path.join seg1028
    (Path.join seg1029
    seg1030)))
    (Path.join (Path.join seg1031
    (Path.join seg1032
    seg1033))
    (Path.join seg1034
    (Path.join seg1035
    seg1036))))
    (Path.join (Path.join (Path.join seg1037
    (Path.join seg1038
    seg1039))
    (Path.join seg1040
    (Path.join seg1041
    seg1042)))
    (Path.join (Path.join seg1043
    (Path.join seg1044
    seg1045))
    (Path.join seg1046
    (Path.join seg1047
    seg1048)))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg1049
    seg1050)
    (Path.join seg1051
    (Path.join seg1052
    seg1053)))
    (Path.join (Path.join seg1054
    (Path.join seg1055
    seg1056))
    (Path.join seg1057
    (Path.join seg1058
    seg1059))))
    (Path.join (Path.join (Path.join seg1060
    seg1061)
    (Path.join seg1062
    (Path.join seg1063
    seg1064)))
    (Path.join (Path.join seg1065
    (Path.join seg1066
    seg1067))
    (Path.join seg1068
    (Path.join seg1069
    seg1070)))))
    (Path.join (Path.join (Path.join (Path.join seg1071
    seg1072)
    (Path.join seg1073
    (Path.join seg1074
    seg1075)))
    (Path.join (Path.join seg1076
    (Path.join seg1077
    seg1078))
    (Path.join seg1079
    (Path.join seg1080
    seg1081))))
    (Path.join (Path.join (Path.join seg1082
    (Path.join seg1083
    seg1084))
    (Path.join seg1085
    (Path.join seg1086
    seg1087)))
    (Path.join (Path.join seg1088
    (Path.join seg1089
    seg1090))
    (Path.join seg1091
    (Path.join seg1092
    seg1093))))))
    (Path.join (Path.join (Path.join (Path.join (Path.join seg1094
    seg1095)
    (Path.join seg1096
    (Path.join seg1097
    seg1098)))
    (Path.join (Path.join seg1099
    (Path.join seg1100
    seg1101))
    (Path.join seg1102
    (Path.join seg1103
    seg1104))))
    (Path.join (Path.join (Path.join seg1105
    (Path.join seg1106
    seg1107))
    (Path.join seg1108
    (Path.join seg1109
    seg1110)))
    (Path.join (Path.join seg1111
    (Path.join seg1112
    seg1113))
    (Path.join seg1114
    (Path.join seg1115
    seg1116)))))
    (Path.join (Path.join (Path.join (Path.join seg1117
    seg1118)
    (Path.join seg1119
    (Path.join seg1120
    seg1121)))
    (Path.join (Path.join seg1122
    (Path.join seg1123
    seg1124))
    (Path.join seg1125
    (Path.join seg1126
    seg1127))))
    (Path.join (Path.join (Path.join seg1128
    (Path.join seg1129
    seg1130))
    (Path.join seg1131
    (Path.join seg1132
    seg1133)))
    (Path.join (Path.join seg1134
    (Path.join seg1135
    seg1136))
    (Path.join seg1137
    (Path.join seg1138
    seg1139)))))))))

end Wheel369

end

theorem OMA.solution : type_of% @OMA.S_oeis_a369272.main :=
  Wheel369.complete Wheel369.first_path Wheel369.cycle_path
