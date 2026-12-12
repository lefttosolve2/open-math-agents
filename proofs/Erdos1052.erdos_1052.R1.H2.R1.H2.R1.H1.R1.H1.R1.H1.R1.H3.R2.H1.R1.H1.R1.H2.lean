import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1

/-!
# The smaller repeated prime has even exponent

This formalizes the odd-exponent branch of @witeg4’s #88800. The finite
part uses a different search from the dyadic blocks in the reference, adapting
our earlier scan for the pair 607, 3967. We use the balance results from
@asher-lanzone and track the least remaining prime
and apply @adammcarter’s path bound to the entire unknown suffix.

Here z denotes the smaller repeated prime and r the larger. An ordinary
prime p is a root when no remaining ordinary prime divides p+1. The list H
records which ordinary primes in the prefix are still available to divide
a root shift. If 1-a/b is the prefix product divided by two, the sum of
2/(p+1) over roots has to be at least a/b up to the error from the three
prime powers. Below u we enumerate these shifts. Above u at most H.length
of them consume a prefix prime. The rest lie in four dyadic families or
are multiples of r or z^4, with a small geometric tail.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace OddPartner

private def R : ℕ := 2^43
private def fee (z : ℕ) : ℕ := if z = 7933 then 2100000 else 230000
private def M : ℕ := 10^18
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

-- Products of trial divisors. We discard only when a gcd is a proper factor.
private def screen (m p : ℕ) : Bool :=
  let d := Nat.gcd p m
  d == 1 || d == p

private def keep (p : ℕ) : Bool :=
  screen 885 p &&
  screen 46560291525350314232145053816831474605404911081278293464764053980436195 p &&
  screen 829845715749557679348203342921615293298221724360617772669848035374573509718022544383117289489783982513076166470515022287913417632501509462391766105106972412309543436071219211452237124764259874035 p

private def seeds (z u : ℕ) : List ℕ → List ℕ
  | [] => [1,z,z*z,z*z*z]
  | h :: t =>
    let l := seeds z u t
    l ++ (l.filter (fun v => h*v ≤ u)).map (h * ·)

private def dyads (lo u : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n =>
    if u < n then [] else
    let l := dyads lo u k (2*n)
    if decide (lo < n) && keep (n-1) then n :: l else l

private def roots (z lo u : ℕ) (H : List ℕ) :=
  ((seeds z u H).flatMap fun v => dyads lo u 46 (2*v)).filter (fun n => n-1 != (z+1)/2)

private def cost (l : List ℕ) (x : ℕ) : ℕ :=
  ((l.filter (fun n => x ≤ n)).map fun n => 2*M/n+1).sum

private def tail (z u : ℕ) (H : List ℕ) : ℕ := fee z + 1140001 + (2*H.length + 16)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def scan (z : ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, H, lo, a, b =>
    let u := min (80*b/a) (R-1)
    let l := roots z (max lo (b/a)) u H
    let g := a*M/b
    let t := tail z u H
    decide (0 < u ∧ u < R ∧ t < g) && l.all fun n =>
      decide (t + cost l n < g) || scan z k (nextH H n) n (a*n-b) (b*(n-1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem first_scan : scan 7933 18 [223,607] 2048 106175 536977087 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem second_scan : scan 16381 18 [31,223,607] 2048 11262113 34371000481 = true := by
  decide +kernel

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  simpa [screen] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma seed_mem {u z v : ℕ} {H : List ℕ}
    (hz : z.Prime) (good : ∀ h ∈ H, Nat.Prime h) (hv : v ≤ u)
    (dv : v ∣ z^3 * H.prod) : v ∈ seeds z u H := by
  induction H generalizing v with
  | nil =>
    simp only [List.prod_nil,mul_one] at dv
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hz).mp dv
    interval_cases i <;> simp [seeds,pow_succ]
  | cons h t ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ t, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * (z^3 * t.prod) := by
      simpa only [List.prod_cons,mul_left_comm (z^3) h] using dv
    simp only [seeds,List.mem_append]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have hw : w ≤ u := le_trans (Nat.le_mul_of_pos_left w ph.pos) hv
      exact Or.inr (List.mem_map.mpr ⟨w,List.mem_filter.mpr
        ⟨ih tg hw (Nat.dvd_of_mul_dvd_mul_left ph.pos dv'),decide_eq_true hv⟩,rfl⟩)
    · exact Or.inl (ih tg hv ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv'))

private def Supported (r z : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c = z ∨ c = r ∨ (c ∈ H ∧ ¬c^2 ∣ n)

variable {r : ℕ}

private lemma odd_part {u z n : ℕ} {H : List ℕ}
    (hz : z.Prime) (good : ∀ h ∈ H, Nat.Prime h) (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported r z H n) (nr : ¬r ∣ n) (nz : ¬z^4 ∣ n) (le : n ≤ u) :
    ∃ v ∈ seeds z u H, ∃ i : ℕ, n = 2^i * (2*v) := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have dv : v ∣ n := eq ▸ dvd_mul_left _ _
  have seed : v ∣ z^3 * H.prod := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p i hp hi
    by_cases h0 : i = 0
    · simp [h0]
    have pi : p ∣ v := dvd_trans (dvd_pow_self p h0) hi
    rcases supp p hp (dvd_trans pi dv) with rfl | rfl | rfl | ⟨mem,ns⟩
    · exact (odd.not_two_dvd_nat pi).elim
    · have small : i ≤ 3 := by
        by_contra! big
        exact nz (dvd_trans (pow_dvd_pow p big) (dvd_trans hi dv))
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ small) _
    · exact (nr (dvd_trans pi dv)).elim
    · have small : i = 1 := by
        by_contra bad
        exact ns (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ i)) (dvd_trans hi dv))
      rw [small,pow_one]
      exact dvd_mul_of_dvd_right (List.dvd_prod mem) _
  refine ⟨v,seed_mem hz good (le_trans (Nat.le_of_dvd hn dv) le) seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma dyad_mem {lo u n v i k : ℕ} (h : n = 2^i * v) (le : n ≤ u)
    (lt : lo < n) (pass : keep (n-1) = true) (fuel : i < k) : n ∈ dyads lo u k v := by
  induction k generalizing i v with
  | zero => omega
  | succ k ih =>
    have vu : v ≤ u := le_trans (Nat.le_mul_of_pos_left v (by positivity : 0 < 2^i)) (h ▸ le)
    rw [dyads,if_neg (not_lt.mpr vu)]
    cases i with
    | zero => simp only [pow_zero,one_mul] at h; subst v; simp [lt,pass]
    | succ j =>
      rw [pow_succ,mul_assoc] at h
      have mem := ih h (by omega)
      split <;> simp [mem]

private lemma root_mem {lo u z p : ℕ} {H : List ℕ}
    (huge : 2^42 ≤ r) (ro : ¬2 ∣ r)
    (hz : z.Prime) (large : 7933 ≤ z) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (ne : p ≠ (z+1)/2) (even : 2 ∣ p+1)
    (supp : Supported r z H (p+1)) (lt : lo < p+1) (le : p+1 ≤ u) (bound : u < R) :
    p+1 ∈ roots z lo u H := by
  have hi := lt_of_le_of_lt le bound
  have nr : ¬r ∣ p+1 := by
    intro d
    have h := (Nat.prime_two.coprime_iff_not_dvd.mpr ro).mul_dvd_of_dvd_of_dvd even d
    have := Nat.le_of_dvd (by omega) h
    unfold R at hi
    omega
  have nz : ¬z^4 ∣ p+1 := by
    have h : R ≤ z^4 := le_trans (by decide : R ≤ 7933^4) (Nat.pow_le_pow_left large 4)
    exact fun d => (not_le_of_gt hi) (h.trans (Nat.le_of_dvd (by omega) d))
  obtain ⟨v,hv,i,e⟩ := odd_part hz good (by omega) even supp nr nz le
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v,hv,dyad_mem e le lt ?_ ?_⟩,by simpa using ne⟩
  · simp [keep,screen_ok _ hp]
  · have h : 2^i ∣ p+1 := e ▸ dvd_mul_right _ _
    by_contra! bad
    exact (not_le_of_gt hi) ((by decide : R ≤ 2^46).trans
      ((Nat.pow_le_pow_right (by decide) bad).trans (Nat.le_of_dvd (by omega) h)))

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private lemma cover {T : Finset ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ n ∈ T, P n ∨ Q n) {a b : ℚ}
    (pa : ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, P n) → ∑ n ∈ X, W n ≤ a)
    (qb : ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, Q n) → ∑ n ∈ X, W n ≤ b) :
    ∑ n ∈ T, W n ≤ a+b := by
  rw [← sum_filter_add_sum_filter_not T P]
  exact add_le_add (pa _ (filter_subset _ _) fun _ hn => (mem_filter.mp hn).2)
    (qb _ (filter_subset _ _) fun n hn => (h n (mem_filter.mp hn).1).resolve_left (mem_filter.mp hn).2)

private lemma scaled {X : Finset ℕ} {d : ℕ} (hd : 0 < d) (dv : ∀ n ∈ X, d ∣ n)
    (h : ∑ n ∈ X.image (· / d), W n ≤ 5) : ∑ n ∈ X, W n ≤ 5 / (d : ℚ) := by
  have eq : ∀ n ∈ X, n/d*d = n := fun n hn => Nat.div_mul_cancel (dv n hn)
  refine le_trans (b := (∑ n ∈ X.image (· / d), W n) / (d : ℚ)) ?_
    (div_le_div_of_nonneg_right h (by positivity))
  rw [sum_image,Finset.sum_div]
  · refine le_of_eq (sum_congr rfl ?_)
    intro n hn
    rw [W,W,div_div,← Nat.cast_mul,eq n hn]
  · intro x hx y hy e
    exact (eq x hx).symm.trans ((congrArg (· * d) e).trans (eq y hy))

private lemma restrict_supp {z x y : ℕ} (hx : Supported r z [] x) (d : y ∣ x) : Supported r z [] y := by
  intro c pc hc
  simpa using hx c pc (dvd_trans hc d)

private lemma smooth_sum {z : ℕ} (huge : 2^42 ≤ r) (large : 7933 ≤ z) (T : Finset ℕ)
    (ok : ∀ n ∈ T, 0 < n ∧ Supported r z [] n) : ∑ n ∈ T, W n ≤ 5 := by
  classical
  suffices aux : ∀ m : ℕ, ∀ T : Finset ℕ, (∀ n ∈ T, 0 < n ∧ Supported r z [] n) →
      (∀ n ∈ T, n ≤ m) → ∑ n ∈ T, W n ≤ 5 from
    aux (T.sup id) T ok (fun _ hn => le_sup (f := id) hn)
  intro m
  induction m with
  | zero =>
    intro T ok le
    have : T = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn => (not_lt.mpr (le n hn)) (ok n hn).1
    simp [this]
  | succ m ih =>
    intro T ok le
    have piece : ∀ d : ℕ, 2 ≤ d → ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, d ∣ n) →
        ∑ n ∈ X, W n ≤ 5 / (d : ℚ) := by
      intro d hd X sub dv
      have data : ∀ n ∈ X.image (· / d), (0 < n ∧ Supported r z [] n) ∧ n ≤ m := by
        intro n hn
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
        obtain ⟨hpos,hx'⟩ := ok x (sub hx)
        have eq : x/d*d = x := Nat.div_mul_cancel (dv x hx)
        have pos : 0 < x/d := Nat.div_pos (Nat.le_of_dvd hpos (dv x hx)) (by omega)
        have less := Nat.div_lt_self hpos (show 1 < d by omega)
        exact ⟨⟨pos,restrict_supp hx' ⟨d,eq.symm⟩⟩,Nat.le_of_lt_succ (lt_of_lt_of_le less (le _ (sub hx)))⟩
      exact scaled (by omega : 0 < d) dv (ih _ (fun n hn => (data n hn).1) (fun n hn => (data n hn).2))
    refine le_trans (b := 2 + (5 / 2 + (5 / (z : ℚ) + 5 / (r : ℚ)))) ?_ ?_
    · apply cover (fun n => n = 1) (fun n => n ≠ 1) (fun n _ => eq_or_ne n 1)
      · intro X sub one
        have ss : X ⊆ {1} := fun n hn => mem_singleton.mpr (one n hn)
        exact le_trans (sum_le_sum_of_subset_of_nonneg ss (f := W) (fun n _ _ => by unfold W; positivity))
          (by norm_num [W])
      · intro X sub ne
        apply cover (fun n => 2 ∣ n) (fun n => z ∣ n ∨ r ∣ n)
        · intro n hn
          obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd (ne n hn)
          rcases (ok n (sub hn)).2 p pp dv with rfl|rfl|rfl|⟨bad,_⟩
          · exact Or.inl dv
          · exact Or.inr (Or.inl dv)
          · exact Or.inr (Or.inr dv)
          · simp at bad
        · exact fun Y s => piece 2 (by decide) Y (s.trans sub)
        · intro Y s decomp
          apply cover (fun n => z ∣ n) (fun n => r ∣ n) decomp
          · exact fun Z t => piece z (by omega) Z (t.trans (s.trans sub))
          · exact fun Z t => piece r (by omega) Z (t.trans (s.trans sub))
    · have hz : (7933 : ℚ) ≤ z := by exact_mod_cast large
      have q := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num : (0 : ℚ) < 7933) hz
      have hr : (2^42 : ℚ) ≤ r := by exact_mod_cast huge
      have q' := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num : (0 : ℚ) < 2^42) hr
      linarith

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * (2*v)) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
  induction T using Finset.induction_on_min generalizing u with
  | empty => simp; positivity
  | insert n T lt ih =>
    have hn := le n (mem_insert_self n T)
    have pos : 0 < n := by omega
    obtain ⟨i,hi⟩ := form n (mem_insert_self n T)
    have next : ∀ m ∈ T, 2*n ≤ m := by
      intro m hm
      obtain ⟨j,hj⟩ := form m (mem_insert_of_mem hm)
      have big : i+1 ≤ j := by
        by_contra! bad
        apply (not_le_of_gt (lt m hm))
        rw [hi,hj]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hi,hj,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) big)
    have key := ih (by omega : 0 < 2*n) next (fun m hm => form _ (mem_insert_of_mem hm))
    rw [sum_insert (fun h => (lt_irrefl n) (lt n h))]
    refine le_trans (add_le_add_right key _) (le_trans (b := 4/(n : ℚ)) ?_ ?_)
    · simp only [W,Nat.cast_mul,Nat.cast_ofNat]; exact le_of_eq (by ring)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hn)

private lemma smooth_tail {z u : ℕ} (huge : 2^42 ≤ r) (hz : z.Prime) (large : 7933 ≤ z) (hu : 0 < u)
    (T : Finset ℕ) (ok : ∀ n ∈ T, u < n ∧ 2 ∣ n ∧ Supported r z [] n) :
    ∑ n ∈ T, W n ≤ 16 / (u : ℚ) + 1140000 / (M : ℚ) := by
  classical
  have piece : ∀ d : ℕ, 0 < d → ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, d ∣ n) →
      ∑ n ∈ X, W n ≤ 5 / (d : ℚ) := by
    intro d hd X sub dv
    apply scaled hd dv
    apply smooth_sum huge large
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨hx',_,supp⟩ := ok x (sub hx)
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (dv x hx)) hd,
      restrict_supp supp ⟨d,(Nat.div_mul_cancel (dv x hx)).symm⟩⟩
  apply cover (fun n => ¬(r ∣ n ∨ z^4 ∣ n)) (fun n => r ∣ n ∨ z^4 ∣ n) (fun _ _ => (em _).symm)
  · intro X sub ns
    let D (v n : ℕ) := ∃ i : ℕ, n = 2^i * (2*v)
    have forms : ∀ n ∈ X, D 1 n ∨ D z n ∨ D (z*z) n ∨ D (z*z*z) n := by
      intro n hn
      obtain ⟨gt,even,supp⟩ := ok n (sub hn)
      obtain ⟨v,hv,eq⟩ := odd_part hz (fun _ h => by simp at h) (by omega) even supp
        (fun d => ns n hn (Or.inl d)) (fun d => ns n hn (Or.inr d)) (le_refl n)
      simp [seeds] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl eq
      · exact Or.inr (Or.inl eq)
      · exact Or.inr (Or.inr (Or.inl eq))
      · exact Or.inr (Or.inr (Or.inr eq))
    have bound : ∀ v : ℕ, ∀ Y : Finset ℕ, Y ⊆ X → (∀ n ∈ Y, D v n) → ∑ n ∈ Y, W n ≤ 4 / (u : ℚ) :=
      fun _ Y s => dyad_sum hu Y (fun n hn => (ok n (sub (s hn))).1.le)
    rw [show 16/(u : ℚ) = 4/u + (4/u + (4/u + 4/u)) by ring]
    apply cover (D 1) (fun n => D z n ∨ D (z*z) n ∨ D (z*z*z) n) forms (bound 1)
    intro Y s decomp
    apply cover (D z) (fun n => D (z*z) n ∨ D (z*z*z) n) decomp
    · exact fun Z t => bound z Z (t.trans s)
    · intro Z t decomp'
      apply cover (D (z*z)) (D (z*z*z)) decomp'
      · exact fun J j => bound (z*z) J (j.trans (t.trans s))
      · exact fun J j => bound (z*z*z) J (j.trans (t.trans s))
  · intro X sub decomp
    refine le_trans (b := 5 / (r : ℚ) + 5 / ((z^4 : ℕ) : ℚ)) ?_ ?_
    · apply cover (fun n => r ∣ n) (fun n => z^4 ∣ n) decomp
      · exact fun Y s => piece r (by omega) Y (s.trans sub)
      · exact fun Y s => piece (z^4) (by positivity) Y (s.trans sub)
    · have hz4 : ((7933^4 : ℕ) : ℚ) ≤ ((z^4 : ℕ) : ℚ) := by exact_mod_cast Nat.pow_le_pow_left large 4
      have hr : (2^42 : ℚ) ≤ r := by exact_mod_cast huge
      refine le_trans (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5)
        (by norm_num) hr) (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num) hz4)) ?_
      norm_num [M]

private lemma roots_tail {z u : ℕ} {H : List ℕ} (huge : 2^42 ≤ r) (hz : z.Prime) (large : 7933 ≤ z) (hu : 0 < u)
    (T : Finset ℕ) (ok : ∀ n ∈ T, u < n ∧ 2 ∣ n ∧ Supported r z H n)
    (unique : ∀ n ∈ T, ∀ m ∈ T, ∀ h ∈ H, h ∣ n → h ∣ m → n = m) :
    ∑ n ∈ T, W n ≤ (2*(H.length : ℚ) + 16) / (u : ℚ) + 1140000 / (M : ℚ) := by
  classical
  rw [add_div,add_assoc]
  apply cover (fun n => ∃ h ∈ H, h ∣ n) (fun n => ¬∃ h ∈ H, h ∣ n) (fun _ _ => em _)
  · intro X sub h
    choose! f mem dv using h
    have card : X.card ≤ H.length := by
      refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
      · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
      · intro x hx y hy e
        exact unique x (sub hx) y (sub hy) (f x) (mem _ hx) (dv _ hx) (e.symm ▸ dv y hy)
    calc ∑ n ∈ X, W n ≤ ∑ _n ∈ X, 2 / (u : ℚ) := by
            refine sum_le_sum (fun n hn => div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
            exact_mod_cast (ok n (sub hn)).1.le
         _ = 2*(X.card : ℚ) / u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr
  · intro X sub ns
    apply smooth_tail huge hz large hu
    intro n hn
    obtain ⟨gt,even,supp⟩ := ok n (sub hn)
    refine ⟨gt,even,fun c pc dv => ?_⟩
    rcases supp c pc dv with h | h | h | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact (ns n hn ⟨c,h,dv⟩).elim

private structure State (r z : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ (z+1)/2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = z ∨ c = r ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
  pos : 0 < a ∧ a < b
  small : (1 - (a : ℚ) / b) * (∏ p ∈ P, A p) < 1
  big : 1 ≤ (1 + (fee z : ℚ) / (M : ℚ)) * (1 - (a : ℚ) / b) * (∏ p ∈ P, A p)

variable {z lo a b : ℕ} {H : List ℕ} {P : Finset ℕ}

private lemma State.even (s : State r z H lo a b P) {p : ℕ} (hp : p ∈ P) : 2 ∣ p+1 := by
  obtain ⟨k,h⟩ := (s.simple p hp).1.odd_of_ne_two (s.simple p hp).2.1
  exact ⟨k+1, by omega⟩

private lemma State.lower (s : State r z H lo a b P) {p : ℕ} (hp : p ∈ P) :
    max lo (b/a) < p+1 := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have aq : (a : ℚ) < b := by exact_mod_cast ab
  have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr aq.le)
  have h : (1 - (a : ℚ) / b) * A p < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ non) s.small
    rw [← prod_singleton A p]
    exact prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      (fun _ _ => by unfold A; positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity))
  unfold A at h
  field_simp at h
  refine max_lt (s.simple p hp).2.2.2 ((Nat.div_lt_iff_lt_mul ap).mpr ?_)
  have : (b : ℚ) < ((p : ℚ)+1)*a := by nlinarith
  exact_mod_cast this

private lemma State.remove (s : State r z H lo a b P) {p : ℕ} (hp : p ∈ P)
    (first : ∀ q ∈ P, p ≤ q) :
    State r z (nextH H (p+1)) (p+1) (a*(p+1)-b) (b*(p+1-1)) (P.erase p) := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have gt : b < a*(p+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ap).mp (lt_of_le_of_lt (le_max_right _ _) (s.lower hp))
  have eq : 1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1)) = (1 - (a : ℚ)/b) * A p := by
    rw [Nat.add_sub_cancel,Nat.cast_sub gt.le]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,A]
    field_simp
    ring
  have cross : (1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1))) * (∏ q ∈ P.erase p, A q) =
      (1 - (a : ℚ)/b) * (∏ q ∈ P, A q) := by rw [eq,mul_assoc,mul_prod_erase _ _ hp]
  constructor
  · intro h hh
    simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at hh
    rcases hh with rfl|⟨mem,_⟩
    · exact (s.simple _ hp).1
    · exact s.good _ mem
  · intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,n2,n4,_⟩ := s.simple q mem
    exact ⟨pr,n2,n4,by have := first q mem; omega⟩
  · intro q hq c pc d
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    rcases s.support q mem c pc d with h|h|h|⟨hc,ns⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    refine Or.inr (Or.inr (Or.inr ⟨?_,ns⟩))
    by_cases e : c = p
    · exact Or.inr (by simp [nextH,e])
    rcases hc with h|h
    · exact Or.inl (mem_erase.mpr ⟨e,h⟩)
    · have notdv : ¬ c ∣ p+1 := fun dv => ne (s.unique _ mem _ hp c (Or.inr h) d dv)
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simpa [Nat.dvd_iff_mod_eq_zero] using notdv⟩))
  · intro q hq r hr c hc
    refine s.unique _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hr) c ?_
    rcases hc with h|h
    · exact Or.inl (mem_of_mem_erase h)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at h
      rcases h with rfl|⟨h,_⟩
      · exact Or.inl hp
      · exact Or.inr h
  · rw [Nat.add_sub_cancel]
    have := Nat.mul_lt_mul_of_pos_right ab (show 0 < p+1 by omega)
    rw [Nat.mul_add b,Nat.mul_one] at this
    omega
  · rw [cross]; exact s.small
  · rw [mul_assoc,cross,← mul_assoc]; exact s.big

private lemma State.step (s : State r z H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (d : c ∣ p+1) : 2*c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  have both := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  exact Nat.le_of_dvd (by omega) both

private lemma State.root (s : State r z H lo a b P) {p : ℕ} (hp : p ∈ P)
    (none : ∀ c ∈ P, ¬c ∣ p+1) : Supported r z H (p+1) := by
  intro c pc d
  rcases s.support p hp c pc d with h|h|h|⟨h,ns⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h.resolve_left (fun e => none c e d),ns⟩))

private lemma path_loss (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, W (q+1)) ≤ (∏ q ∈ Q, B q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp : (2 : ℚ) ≤ p := by exact_mod_cast high p (mem_insert_self p Q)
    have eq : (B p)⁻¹ = 1 - W (p+1) := by
      simp only [B,W,inv_div,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    have pos : 0 ≤ 1 - W (p+1) := by
      rw [← eq]; unfold B
      exact inv_nonneg.mpr (div_nonneg (by positivity) (by linarith))
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, W (q+1) := sum_nonneg (fun _ _ => by unfold W; positivity)
    have pn : 0 ≤ W (p+1) := by unfold W; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.loss (s : State r z H lo a b P) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported r z H n) ∧
      (a : ℚ) / b ≤ (fee z : ℚ) / (M : ℚ) + ∑ n ∈ T, W n := by
  classical
  have choose : ∀ p : ℕ, ∃ c : ℕ, (c ∈ P → c ∣ p+1) ∧ (c ∉ P → ∀ d ∈ P, ¬d ∣ p+1) := by
    intro p
    by_cases h : ∃ c ∈ P, c ∣ p+1
    · obtain ⟨c,hc,d⟩ := h
      exact ⟨c,fun _ => d,fun e => (e hc).elim⟩
    · exact ⟨2,fun h2 => ((s.simple _ h2).2.1 rfl).elim,fun _ d hd e => h ⟨d,hd,e⟩⟩
  choose f hf using choose
  let Q := P.filter fun p => f p ∉ P
  have high : ∀ p ∈ P, 2 ≤ p := fun p h => (s.simple p h).1.two_le
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, B q := by
    refine path_bound f B P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => one_add_le_B (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact B_step (high _ h) (s.step hp h ((hf p).1 h))
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, B q := by
      apply prod_pos
      intro q hq
      have h : (2 : ℚ) ≤ q := by exact_mod_cast high q (mem_filter.mp hq).1
      exact div_pos (by positivity) (by linarith)
    have loss : (∏ q ∈ Q, B q)⁻¹ ≤ (1 + (fee z : ℚ) / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ ((fee z : ℚ) / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma list_cost (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n) :
    (∑ n ∈ X, W n) * (M : ℚ) ≤ ((l.map fun n => 2*M/n+1).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X W h,add_mul]
      refine add_le_add ?_ key
      have eq : W n * (M : ℚ) = ((↑(2*M) : ℚ)) / n := by unfold W; push_cast; ring
      rw [eq]
      simpa only [Nat.cast_add,Nat.cast_one] using roundup (n := 2*M) (pos n h)
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (huge : 2^42 ≤ r) (s : State r z H lo a b P) (hz : z.Prime) (large : 7933 ≤ z)
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported r z H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail z u H + (l.map fun n => 2*M/n+1).sum := by
  obtain ⟨T,prop,loss⟩ := s.loss
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  have ht : ∑ n ∈ T.filter (fun n => u < n), W n ≤
      (2*(H.length : ℚ) + 16) / (u : ℚ) + 1140000 / (M : ℚ) := by
    apply roots_tail huge hz large hu
    · intro n hn
      obtain ⟨mem,gt⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact ⟨gt,s.even hp,supp⟩
    · intro n hn m hm c hc d e
      obtain ⟨p,hp,rfl,_⟩ := prop n (mem_filter.mp hn).1
      obtain ⟨q,hq,rfl,_⟩ := prop m (mem_filter.mp hm).1
      exact congrArg (·+1) (s.unique p hp q hq c (Or.inr hc) d e)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), W n) * (M : ℚ) ≤
      ((l.map fun n => 2*M/n+1).sum : ℕ) := by
    apply list_cost
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      omega
  have tf : ((2*(H.length : ℚ) + 16) / u + 1140000 / (M : ℚ)) * M + (fee z : ℚ) ≤ (tail z u H : ℚ) := by
    have h := roundup (n := (2*H.length+16)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0),div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  rw [← sum_filter_add_sum_filter_not T (fun n => u < n)] at loss
  have hl := mul_le_mul_of_nonneg_right loss (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private lemma sound (huge : 2^42 ≤ r) (ro : ¬2 ∣ r) (hz : z.Prime) (large : 7933 ≤ z) (k : ℕ) (s : State r z H lo a b P)
    (pass : scan z k H lo a b = true) : False := by
  induction k generalizing H lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := min (80*b/a) (R-1)
    let l := roots z (max lo (b/a)) u H
    change (decide (0 < u ∧ u < R ∧ tail z u H < a*M/b) && l.all (fun n =>
      decide (tail z u H + cost l n < a*M/b) || scan z k (nextH H n) n (a*n-b) (b*(n-1)))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨hu,ur,low⟩ := of_decide_eq_true check
    have inside : ∀ p ∈ P, Supported r z H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem huge ro hz large s.good (s.simple p hp).1 (s.simple p hp).2.2.1
        (s.even hp) sup (s.lower hp) le ur
    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold huge hz large hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
      exact (not_le_of_gt low) (by simpa using key)
    obtain ⟨q,hq,lq⟩ := some_small
    have ne : P.Nonempty := ⟨q,hq⟩
    let p := P.min' ne
    have hp := P.min'_mem ne
    have first : ∀ r ∈ P, p ≤ r := fun r hr => min'_le P _ hr
    have sup : Supported r z H (p+1) := by
      apply s.root hp
      intro c hc d
      have hh := s.step hp hc d
      have := first c hc
      have := (s.simple c hc).1.two_le
      omega
    have mem := inside p hp sup (le_trans (Nat.add_le_add_right (first q hq) 1) lq)
    have branch := List.all_eq_true.mp branches (p+1) mem
    rcases Bool.or_eq_true_iff.mp branch with done | recu
    · apply (not_le_of_gt (of_decide_eq_true done))
      apply s.threshold huge hz large hu (l.filter (fun n => p+1 ≤ n))
      intro r hr sp le
      exact List.mem_filter.mpr ⟨inside r hr sp le,decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩
    · exact ih (s.remove hp first) recu

private def smallPrimes : Finset ℕ := {3,5,7,19,31,223,607}

private structure Data (r z : ℕ) (P : Finset ℕ) : Prop where
  hp : ∀ p ∈ insert z P, Nat.Prime p ∧ p ≠ 2
  huge : 2^42 ≤ r
  ro : ¬2 ∣ r
  lower : 2100 ≤ z
  upper : z ≤ 24989
  sub : smallPrimes ⊆ P
  absent : z ∉ P
  size : ∀ p ∈ P, p ∉ smallPrimes → 2100 ≤ p
  closed : ∀ p ∈ insert z P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 →
    c = z ∨ c = r ∨ (c ∈ P ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ insert z P, ∀ q ∈ insert z P, ∀ c ∈ P, c ∣ p+1 → c ∣ q+1 → p = q

private def candidates : List ℕ := [31,223,607,3967,7933,8191,16381,19423]

private lemma classify (d : Data r z P) (res : 4 ∣ z-1) : z = 7933 ∨ z = 16381 := by
  have good : ∀ h ∈ candidates, Nat.Prime h := by
    intro h hh
    simp [candidates] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have cert : ∀ n ∈ roots 65537 2100 24990 candidates, n-1 ∈ candidates := by decide +kernel
  have aux (p : ℕ) (hp : p ∈ insert z P) (low : 2100 ≤ p) (up : p ≤ z) : p ∈ candidates := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      obtain ⟨pr,n2⟩ := d.hp p hp
      have pu := up.trans d.upper
      have even : 2 ∣ p+1 := by
        obtain ⟨k,e⟩ := pr.odd_of_ne_two n2
        exact ⟨k+1,by omega⟩
      have supp : Supported r 65537 candidates (p+1) := by
        intro c pc dv
        by_cases h : c = 2
        · exact Or.inl h
        have lt : c < p := by
          have both := (Nat.prime_two.coprime_iff_not_dvd.mpr
            (pc.odd_of_ne_two h).not_two_dvd_nat).mul_dvd_of_dvd_of_dvd even dv
          have := Nat.le_of_dvd (by omega) both
          omega
        have hbig := d.huge
        rcases d.closed p hp c pc h dv with e|e|⟨mem,ns⟩
        · omega
        · omega
        refine Or.inr (Or.inr (Or.inr ⟨?_,ns⟩))
        by_cases small : c ∈ smallPrimes
        · have used : ∀ i ∈ smallPrimes, i ∈ candidates ∨ ∃ q ∈ smallPrimes, i ∣ q+1 := by decide
          rcases used c small with hc|⟨q,hq,dq⟩
          · exact hc
          have := d.unique p hp q (mem_insert_of_mem (d.sub hq)) c mem dv dq
          have := (by decide : ∀ x ∈ smallPrimes, x < 2100) q hq
          omega
        exact ih c lt (mem_insert_of_mem mem) (d.size c mem small) (lt.le.trans up)
      have h := root_mem d.huge d.ro (by norm_num : Nat.Prime 65537) (by decide) good pr
        (by omega) even supp (by omega : 2100 < p+1) (by omega : p+1 ≤ 24990) (by decide)
      simpa using cert (p+1) h
  have hz := aux z (mem_insert_self _ _) d.lower le_rfl
  simp [candidates] at hz
  have := d.lower
  omega

private lemma finish (d : Data r z P) (large : 7933 ≤ z)
    (F : Finset ℕ) (H : List ℕ) (a b : ℕ)
    (low : (∏ p ∈ P, A p) < 2) (high : 2 ≤ (1 + (fee z : ℚ)/M) * (∏ p ∈ P, A p))
    (choice : (z+1)/2 ∈ F) (subset : smallPrimes ⊆ F) (sub : F ⊆ P)
    (inH : ∀ h ∈ H, h ∈ F)
    (used : ∀ c ∈ F, c ∈ H ∨ ∃ q ∈ insert z F, c ∣ q+1)
    (factor : (∏ p ∈ F, A p) = 2 * (1 - (a : ℚ)/b)) (ab : 0 < a ∧ a < b)
    (pass : scan z 18 H 2048 a b = true) : False := by
  have decomp : (∏ p ∈ P, A p) = 2 * (1 - (a : ℚ)/b) * (∏ p ∈ P \ F, A p) := by
    rw [← factor,mul_comm,prod_sdiff sub]
  rw [decomp] at low high
  refine sound d.huge d.ro (d.hp z (mem_insert_self _ _)).1 large 18 (P := P \ F) ?_ pass
  constructor
  · exact fun h hh => (d.hp h (mem_insert_of_mem (sub (inH h hh)))).1
  · intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    obtain ⟨pr,n2⟩ := d.hp p (mem_insert_of_mem mem)
    have := d.size p mem (fun e => out (subset e))
    exact ⟨pr,n2,fun e => out (e.symm ▸ choice),by omega⟩
  · intro p hp c pc dv
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    by_cases e : c = 2
    · exact Or.inl e
    rcases d.closed _ (mem_insert_of_mem mem) c pc e dv with h|h|⟨hc,ns⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    refine Or.inr (Or.inr (Or.inr ⟨?_,ns⟩))
    by_cases f : c ∈ F
    · rcases used c f with h|⟨q,hq,dq⟩
      · exact Or.inr h
      have eq := d.unique p (mem_insert_of_mem mem) q (insert_subset_insert z sub hq) c hc dv dq
      subst q
      exact (out ((mem_insert.mp hq).resolve_left (fun e => d.absent (e ▸ mem)))).elim
    · exact Or.inl (mem_sdiff.mpr ⟨hc,f⟩)
  · intro p hp q hq c hc
    apply d.unique _ (mem_insert_of_mem (mem_sdiff.mp hp).1) _ (mem_insert_of_mem (mem_sdiff.mp hq).1) c
    exact hc.elim (fun h => (mem_sdiff.mp h).1) (fun h => sub (inH c h))
  · exact ab
  · linarith
  · linarith

private lemma abundance {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : 0 < K)
    (eq : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have e := congrArg (fun t : ℕ => (t:ℚ)) eq
    push_cast at e
    exact e
  have hpos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := prod_pos fun _ hp => by exact_mod_cast (hP _ hp).1.pos
  have hKq : (0:ℚ) < K := by exact_mod_cast hK
  have factor : ∏ p ∈ P, (1+1/(p:ℚ)) = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P, (p:ℚ)) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h : (0:ℚ) < p := by exact_mod_cast (hP _ hp).1.pos
    field_simp
  rw [factor]
  rw [pow_succ] at hcast
  field_simp
  linarith

private lemma squeeze (d : Data r z P) (cases : z = 7933 ∨ z = 16381)
    {m e f : ℕ} (hm : 128 ≤ m) (he : 3 ≤ e) (hf : 2 ≤ f)
    (eq : (2^m + 1) * ((1 + z^e)*(1 + r^f)) * ∏ p ∈ P, (p + 1) =
      2^(m+1) * (z^e*r^f) * ∏ p ∈ P, p) :
    (∏ p ∈ P, A p) < 2 ∧ 2 ≤ (1 + (fee z : ℚ)/M) * (∏ p ∈ P, A p) := by
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => d.hp p (mem_insert_of_mem hp)
  have zl := d.lower
  have rl := d.huge
  have zp : 0 < z := by omega
  have rp : 0 < r := by omega
  have e0 := abundance hP (by positivity : 0 < z^e*r^f) eq
  have key : (1 + 1 / (2:ℚ)^m) * ((1 + 1 / (z:ℚ)^e) * (1 + 1 / (r:ℚ)^f)) *
      (∏ p ∈ P, A p) = 2 := by
    refine Eq.trans ?_ e0
    push_cast
    unfold A
    field_simp <;> ring
  have ub : (1 + 1 / (2:ℚ)^m) * ((1 + 1 / (z:ℚ)^e) * (1 + 1 / (r:ℚ)^f)) ≤
      1 + (fee z : ℚ)/M := by
    have h1 : (1:ℚ) ≤ z := by exact_mod_cast zp
    have h2 : (2^42:ℚ) ≤ r := by exact_mod_cast rl
    have h3 : ((2^42:ℚ)^2) ≤ (r:ℚ)^f := le_trans (pow_le_pow_left₀ (by positivity) h2 2)
      (pow_le_pow_right₀ (by linarith) hf)
    refine le_trans (b := (1 + 1 / (2:ℚ)^128) * ((1 + 1 / (z:ℚ)^3) * (1 + 1 / (2^42:ℚ)^2))) ?_ ?_
    · gcongr <;> norm_num
    · rcases cases with rfl|rfl <;> norm_num [fee,M]
  have gt : 1 < (1 + 1 / (2:ℚ)^m) * ((1 + 1 / (z:ℚ)^e) * (1 + 1 / (r:ℚ)^f)) := by
    exact one_lt_mul_of_lt_of_le (by simp) (one_le_mul_of_one_le_of_one_le (by simp) (by simp))
  have pos : 0 < ∏ p ∈ P, A p := prod_pos fun _ _ => by unfold A; positivity
  exact ⟨by linarith [mul_lt_mul_of_pos_right gt pos],key.symm.le.trans
    (mul_le_mul_of_nonneg_right ub pos.le)⟩

-- Move a factor z+1 out of the repeated part. The ordinary-prime balance
-- now applies to z as well, including uniqueness of every consumed factor.
private lemma extend {m e f : ℕ} (odd : Odd e)
    (hp : ∀ p ∈ insert z P, Nat.Prime p ∧ p ≠ 2) (hr : r.Prime)
    (absent : z ∉ P) (absent' : r ∉ P)
    (eq : (2^m + 1) * ((1 + z^e)*(1 + r^f)) * ∏ p ∈ P, (p + 1) =
      2^(m+1) * (z^e*r^f) * ∏ p ∈ P, p) :
    (∀ p ∈ insert z P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 →
      c = z ∨ c = r ∨ (c ∈ P ∧ ¬c^2 ∣ p+1)) ∧
    (∀ p ∈ insert z P, ∀ q ∈ insert z P, ∀ c ∈ P, c ∣ p+1 → c ∣ q+1 → p = q) := by
  obtain ⟨l,hl⟩ := (show z+1 ∣ 1+z^e by
    rw [add_comm 1];simpa using odd.nat_add_dvd_pow_add_pow z 1)
  have h : (2^m + 1) * (l*(1+r^f)*z) * ∏ p ∈ insert z P, (p + 1) =
      2^(m+1) * (z^e*r^f) * ∏ p ∈ insert z P, p := by
    rw [hl] at eq
    rw [prod_insert absent,prod_insert absent]
    linear_combination z * eq
  have hz := (hp z (mem_insert_self _ _)).1
  have hk : ∀ c : ℕ, c.Prime → c ∣ z^e*r^f → c ∈ ({z,r} : Finset ℕ) := by
    intro c pc d
    simp only [mem_insert,mem_singleton]
    exact (pc.dvd_mul.mp d).imp (fun h => (Nat.prime_dvd_prime_iff_eq pc hz).mp (pc.dvd_of_dvd_pow h))
      (fun h => (Nat.prime_dvd_prime_iff_eq pc hr).mp (pc.dvd_of_dvd_pow h))
  obtain ⟨closed,_,unique,_,_,square,_⟩ := facts hp hk h
  constructor
  · intro p mem c pc n2 dv
    by_cases h : c ∈ ({z,r} : Finset ℕ)
    · simp only [mem_insert,mem_singleton] at h
      exact h.imp_right Or.inl
    have mem' := closed c pc n2 h p mem dv
    have ne : c ≠ z := fun e => h (mem_insert.mpr (Or.inl e))
    exact Or.inr (Or.inr ⟨(mem_insert.mp mem').resolve_left ne,by
      rw [pow_two];exact square c pc n2 h p mem⟩)
  · intro p mem q mq c mc
    obtain ⟨pc,n2⟩ := hp c (mem_insert_of_mem mc)
    apply unique c pc n2 _ p mem q mq
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact absent mc
    · exact absent' mc

private lemma solve (d : Data r z P) (res : 4 ∣ z-1)
    {m e f : ℕ} (hm : 128 ≤ m) (he : 3 ≤ e) (hf : 2 ≤ f)
    (eq : (2^m + 1) * ((1 + z^e)*(1 + r^f)) * ∏ p ∈ P, (p + 1) =
      2^(m+1) * (z^e*r^f) * ∏ p ∈ P, p) : False := by
  have cases := classify d res
  obtain ⟨low,high⟩ := squeeze d cases hm he hf eq
  have extra (p : ℕ) (hp : p.Prime) (n2 : p ≠ 2) (small : p < z) (dv : p ∣ z+1) : p ∈ P := by
    have := d.upper
    have := d.huge
    rcases d.closed z (mem_insert_self _ _) p hp n2 dv with h|h|h
    · omega
    · omega
    · exact h.1
  rcases cases with rfl|rfl
  · have mem := extra 3967 (by norm_num) (by decide) (by decide) (by decide)
    refine finish d (by decide) (insert 3967 smallPrimes) [223,607] 106175 536977087 low high
      (by decide) (by decide) (insert_subset mem d.sub) (by decide) (by decide) ?_ (by decide) first_scan
    norm_num [smallPrimes,A,prod_insert]
  · have mem := extra 8191 (by norm_num) (by decide) (by decide) (by decide)
    refine finish d (by decide) (insert 8191 smallPrimes) [31,223,607] 11262113 34371000481 low high
      (by decide) (by decide) (insert_subset mem d.sub) (by decide) (by decide) ?_ (by decide) second_scan
    norm_num [smallPrimes,A,prod_insert]

end OddPartner

open OddPartner

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro n z r hyp hm huge res odd
  obtain ⟨h,pair,zl,zu,_,fixed,small⟩ := hyp
  have hs (q : ℕ) : q ∈ ({z,r} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    rw [pair,mem_insert,mem_singleton]
  obtain ⟨pz,z2,zd⟩ := (hs z).mp (by simp)
  obtain ⟨pr,r2,rd⟩ := (hs r).mp (by simp)
  have ep := (pz.pow_dvd_iff_le_factorization h.2.ne').mp zd
  have fp := (pr.pow_dvd_iff_le_factorization h.2.ne').mp rd
  have e3 : 3 ≤ n.factorization z := by obtain ⟨i,hi⟩ := odd;omega
  have h2 := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega)
  rw [← Nat.factorization_def n Nat.prime_two] at hm
  let S : Finset ℕ := {z,r}
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have simple : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ S := by
    intro p hp
    obtain ⟨e,out⟩ := mem_filter.mp hp
    obtain ⟨ne,mem⟩ := mem_erase.mp e
    exact ⟨Nat.prime_of_mem_primeFactors mem,ne,out⟩
  have balance := kernel_balance (N := S) h h2 (by
    intro p hp n2 out
    simp only [S,mem_insert,mem_singleton,not_or] at out
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact OMA.Erdos1052HighSupplier.simple_of_not_kernel h hs pp n2 dv out.1 out.2)
  have es : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    rw [mem_filter]
    exact and_iff_right_of_imp (fun mem => by
      obtain ⟨pp,n2,dv⟩ := (hs p).mp mem
      exact mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pp,Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) dv,h.2.ne'⟩⟩)
  have ne : z ∉ ({r} : Finset ℕ) := by simp;omega
  rw [es,show S = {z,r} from rfl,prod_insert ne,prod_insert ne,prod_singleton,prod_singleton] at balance
  have absent : z ∉ P := fun hz => (simple z hz).2.2 (by simp [S])
  have absent' : r ∉ P := fun hr => (simple r hr).2.2 (by simp [S])
  have hp : ∀ p ∈ insert z P, p.Prime ∧ p ≠ 2 := by
    intro p mem
    rcases mem_insert.mp mem with rfl|m
    · exact ⟨pz,z2⟩
    · exact ⟨(simple p m).1,(simple p m).2.1⟩
  obtain ⟨closed,unique⟩ := OddPartner.extend odd hp pr absent absent' balance
  refine OddPartner.solve (P := P) (r := r) (z := z)
    ⟨hp,huge,(pr.odd_of_ne_two r2).not_two_dvd_nat,zl,zu,?_,absent,?_,closed,unique⟩ res hm e3 fp balance
  · intro p mem
    have pl := (by decide : ∀ p ∈ smallPrimes, p ∈ ([3,5,7,19,31,223,607] : List ℕ)) p mem
    simp [smallPrimes] at mem
    have aux : p.Prime ∧ p ≠ 2 ∧ p < 2100 := by
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨aux.2.1,Nat.mem_primeFactors.mpr
      ⟨aux.1,fixed p pl,h.2.ne'⟩⟩,?_⟩
    simp only [S,mem_insert,mem_singleton]
    omega
  · intro p mem out
    by_contra! lt
    obtain ⟨pp,n2,_⟩ := simple p mem
    have dv := Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp mem).1).2
    have eq := (small p pp dv lt).resolve_left n2
    exact out (by simpa [smallPrimes] using eq)
