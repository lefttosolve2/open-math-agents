import OMAReductions.R_oeis_a352968_R1

/-!
# Surjectivity of A352968

Credit: @billylubanski

Assume that a positive integer is missing and let p be a prime dividing it.
Eventually the smaller of the preceding pair (the driver) avoids p. The
reciprocal bound and divergence over primes give arbitrarily large primes
q with pq, p²q and p³q all in the sequence.

For any one of these three outputs Dq, the driver must contain q and
be strictly smaller than Dq, since otherwise Dq would drive the next step.
Write the driver as dq with d < D. If d > 1, let r be a prime divisor of d.
There are two distinct intermediate numbers of the form r^a p^b with a > 0
between dq and Dq. Both have already been selected, since r divides dq.
Each was selected through r, since large drivers avoid p. Thus both came
after dq by greedy minimality. There is at most one slot after the driver
and before Dq, a contradiction. Hence d = 1. All three outputs have the
same driver q, although a term can drive at most twice.

The initial lemmas below, including the reciprocal bound on missing numbers,
come from the merged alternative reduction R2. The original index identities
are due to @perturbedmuffin (R1). Individual source links precede the lemmas.
-/
namespace OMA.Cover352968
open OMA.S_oeis_a352968

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L37-L40 (via LTS Wiki)
lemma length_terms (j : ℕ) : (terms j).length = j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L42-L44 (via LTS Wiki)
lemma rev_terms_succ (j : ℕ) :
    (terms (j + 1)).reverse = (terms j).reverse ++ [next (terms j)] := by
  simp [terms]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L46-L51 (via LTS Wiki)
lemma stable (k m i : ℕ) (hkm : k ≤ m) (hi : i < k + 3) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [rev_terms_succ, List.getD_append _ _ _ _ (by simp [length_terms]; omega), ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L53-L58 (via LTS Wiki)
lemma a_eq (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) : a i = (terms k).reverse.getD (i - 1) 0 := by
  unfold a
  rw [if_neg (by omega)]
  rcases le_total i k with h | h
  · exact (stable i k (i - 1) h (by omega)).symm
  · exact stable k i (i - 1) h (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L60-L62 (via LTS Wiki)
lemma a_one : a 1 = 1 := by
  rw [a_eq 0 1 le_rfl (by omega)]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L64-L66 (via LTS Wiki)
lemma a_two : a 2 = 2 := by
  rw [a_eq 0 2 (by omega) (by omega)]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L68-L70 (via LTS Wiki)
lemma a_three : a 3 = 3 := by
  rw [a_eq 0 3 (by omega) (by omega)]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L72-L75 (via LTS Wiki)
lemma a_add_four (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [a_eq (k + 1) (k + 4) (by omega) (by omega), rev_terms_succ,
    List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L77-L79 (via LTS Wiki)
lemma mem_terms (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) : a i ∈ terms k := by
  rw [a_eq k i hi hik, List.getD_eq_getElem _ _ (by simp [length_terms]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L81-L90 (via LTS Wiki)
lemma get_pair (n : ℕ) :
    (terms n).getD 0 0=a (n+3) ∧ (terms n).getD 1 0=a (n+2) := by
  cases n with
  | zero => exact ⟨a_three.symm,a_two.symm⟩
  | succ n =>
    constructor
    · exact (a_add_four n).symm
    · cases n with
      | zero => exact a_three.symm
      | succ n => exact (a_add_four n).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L92-L101 (via LTS Wiki)
lemma hist_iff {v n : ℕ} : v ∈ terms n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=v := by
  constructor
  · intro hv
    obtain ⟨t,ht,he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hv)
    have hb : t < n+3 := by simpa [length_terms] using ht
    refine ⟨t+1,by omega,by omega,?_⟩
    rw [a_eq n (t+1) (by omega) (by omega)]
    exact (List.getD_eq_getElem _ 0 ht).trans he
  · rintro ⟨i,hi,hn,he⟩
    exact he ▸ mem_terms n i hi hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L103-L109 (via LTS Wiki)
lemma entry_le_sum {L : List ℕ} {v : ℕ} (h : v ∈ L) : v ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact (ih h).trans (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L111-L121 (via LTS Wiki)
lemma select_if {L : List ℕ} {c : ℕ} (h : 1 < c) (he : min (L.getD 1 0) (L.getD 0 0)=c) :
    0 < next L ∧ next L ∉ L ∧ 1 < (next L).gcd c := by
  rw [← he]
  apply Nat.sInf_mem (s := {v : ℕ | 0 < v ∧ v ∉ L ∧ 1 < v.gcd (min (L.getD 1 0) (L.getD 0 0))})
  have hle : L.sum < (L.sum+1)*c := by
    have hmult := Nat.mul_le_mul_left (L.sum+1) (show 1 ≤ c by omega)
    simp only [Nat.mul_one] at hmult
    omega
  refine ⟨(L.sum+1)*c,by omega,fun hh => hle.not_ge (entry_le_sum hh),?_⟩
  rw [he,Nat.gcd_eq_right (dvd_mul_left c _)]
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L123-L135 (via LTS Wiki)
lemma good_pairs (n : ℕ) : 1 < a (n+2) ∧ 1 < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_three]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    have pair := get_pair n
    have hh := select_if (L:=terms n) (lt_min ih.1 ih.2) (by rw [pair.1,pair.2])
    rw [← a_add_four] at hh
    have one := mem_terms n 1 (by decide) (by omega)
    rw [a_one] at one
    have hne : a (n+4) ≠ 1 := fun he => hh.2.1 (he ▸ one)
    change 1 < a (n+4)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L137-L142 (via LTS Wiki)
lemma selected (n : ℕ) :
    0 < a (n+4) ∧ a (n+4) ∉ terms n ∧ 1 < (a (n+4)).gcd (min (a (n+2)) (a (n+3))) := by
  obtain ⟨h1,h2⟩ := good_pairs n
  obtain ⟨he1,he2⟩ := get_pair n
  have hb := select_if (L:=terms n) (lt_min h1 h2) (by rw [he1,he2])
  rwa [← a_add_four] at hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L144-L149 (via LTS Wiki)
lemma eligible {n v : ℕ} (hv : 0 < v) (hnew : v ∉ terms n)
    (hcop : 1 < v.gcd (min (a (n+2)) (a (n+3)))) : a (n+4) ≤ v := by
  rw [a_add_four]
  apply Nat.sInf_le
  obtain ⟨h1,h2⟩ := get_pair n
  exact ⟨hv,hnew,by simpa only [h1,h2] using hcop⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L151-L153 (via LTS Wiki)
lemma prime_eligible {n p v : ℕ} (hp : p.Prime) (hv : 0 < v) (hnew : v ∉ terms n)
    (hd : p ∣ min (a (n+2)) (a (n+3))) (hpv : p ∣ v) : a (n+4) ≤ v :=
  eligible hv hnew (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd hpv hd)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L155-L160 (via LTS Wiki)
lemma distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 4 with h|h
  · interval_cases j <;> interval_cases i <;> simp [a_one,a_two,a_three]
  · obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
    intro he
    exact (selected k).2.1 (he ▸ mem_terms k i hi (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L162-L166 (via LTS Wiki)
lemma positive {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  by_cases h : 4 ≤ i
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+4 := ⟨i-4,by omega⟩
    exact (selected k).1
  · interval_cases i <;> simp [a_one,a_two,a_three]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L168-L175 (via LTS Wiki)
lemma escape (m : ℕ) : ∃ N, ∀ n ≥ N, m < a (n+4) := by
  have inj : Function.Injective (fun i => a (i+4)) := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct (by omega) (by omega) he).elim
    · exact h
    · exact (distinct (by omega) (by omega) he.symm).elim
  exact Filter.eventually_atTop.mp (inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L179-L254 (via LTS Wiki)
lemma dilation_packing {c : ℕ → ℕ} {C F : ℕ} (hf : 0 < F)
    (inj : Function.Injective c) (bound : ∀ i, c i ≤ C*(i+1))
    (avoid : ∀ L, 0 < L → F.Coprime L → ∃ N, ∀ j ≥ N, (c j).Coprime L) : False := by
  classical
  let A := 4*F*C
  let K := A+2
  let d := fun z : ℕ => z*F+1
  let L := (Finset.range (2^K)).prod d
  have dpos (z : ℕ) : 0 < d z := Nat.succ_pos _
  have hL : 0 < L := Finset.prod_pos (fun z _ => dpos z)
  have hcop : F.Coprime L := Nat.Coprime.prod_right (fun i _ =>
    (Nat.coprime_mul_right_add_right F 1 i).mpr (Nat.coprime_one_right _))
  obtain ⟨N,hN⟩ := avoid L hL hcop
  let M := 2^K*(N+1)
  have mpos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.succ_pos _)
  let scale := fun h t : ℕ => 2^h + t % (2^h)
  have near (h t : ℕ) : 2^h ≤ scale h t ∧ scale h t < 2^(h+1) := by
    have hh := Nat.mod_lt t (Nat.pow_pos (by decide : 0 < 2) (n:=h))
    dsimp [scale]
    rw [pow_succ]
    omega
  have divL {h : ℕ} (hk : h < K) (t : ℕ) : d (scale h t) ∣ L :=
    Finset.dvd_prod_of_mem d (Finset.mem_range.mpr
      ((near h t).2.trans_le (Nat.pow_le_pow_right (by decide) (show h+1 ≤ K by omega))))
  let code := fun h t : ℕ => c (N + t/2^h) * d (scale h t)
  have upper {h t : ℕ} (hk : h < K) (ht : t < M) : code h t ≤ A*M := by
    let z := 2^h
    have zp : 0 < z := Nat.pow_pos (by decide : 0 < 2)
    have hz : z ≤ 2^K := Nat.pow_le_pow_right (by decide) hk.le
    have ens : z*(N+1) ≤ M := Nat.mul_le_mul_right (N+1) hz
    have rest : z*(t/z) ≤ t := Nat.mul_div_le _ _
    have hs : z*(N + t/z + 1) ≤ 2*M := by nlinarith only [ens,rest,ht]
    have hnear := (near h t).2
    rw [pow_succ] at hnear
    have small : scale h t + 1 ≤ 2*z := by dsimp [z]; omega
    have hb : d (scale h t) ≤ 2*F*z := by
      have := Nat.mul_le_mul_right F small
      dsimp only [d]
      nlinarith only [this,hf]
    have hh := Nat.mul_le_mul (bound (N+t/z)) hb
    change c (N+t/z)*d (scale h t) ≤ (4*F*C)*M
    nlinarith only [hh,Nat.mul_le_mul_left (2*F*C) hs]
  have unique {h k t s : ℕ} (hh : h < K) (hk : k < K)
      (eq : code h t=code k s) : h=k ∧ t=s := by
    have gcd_eq := congrArg (fun x : ℕ => x.gcd L) eq
    change (c (N+t/2^h)*d (scale h t)).gcd L=(c (N+s/2^k)*d (scale k s)).gcd L at gcd_eq
    rw [Nat.gcd_mul_of_coprime_of_dvd (hN _ (Nat.le_add_right _ _)) (divL hh t),
      Nat.gcd_mul_of_coprime_of_dvd (hN _ (Nat.le_add_right _ _)) (divL hk s)] at gcd_eq
    have scaled : scale h t=scale k s := by
      apply Nat.eq_of_mul_eq_mul_right hf
      exact Nat.add_right_cancel gcd_eq
    have same : h=k := by
      rcases lt_trichotomy h k with hlt|h0|hlt
      · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ k by omega)
        exact False.elim (((near h t).2.trans_le (hb.trans (near k s).1)).ne scaled)
      · exact h0
      · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ h by omega)
        exact False.elim (((near k s).2.trans_le (hb.trans (near h t).1)).ne scaled.symm)
    subst k
    have modulo : t % 2^h = s % 2^h := Nat.add_left_cancel scaled
    change c (N+t/2^h)*d (scale h t)=c (N+s/2^h)*d (scale h s) at eq
    rw [scaled] at eq
    have quotient := Nat.add_left_cancel (inj (Nat.eq_of_mul_eq_mul_right (dpos _) eq))
    exact ⟨rfl,by simpa only [← modulo,← quotient,Nat.mod_add_div] using
      (Nat.mod_add_div s (2^h)).symm.symm⟩
  let f : Fin K × Fin M → Fin (A*M+1) := fun v => ⟨code v.1.val v.2.val,by
    have := upper v.1.isLt v.2.isLt
    omega⟩
  have finj : Function.Injective f := by
    intro v w he
    obtain ⟨h,t⟩ := unique v.1.isLt w.1.isLt (congrArg Fin.val he)
    exact Prod.ext (Fin.ext h) (Fin.ext t)
  have hc := Fintype.card_le_of_injective f finj
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  change (A+2)*M ≤ A*M+1 at hc
  nlinarith only [hc,mpos]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L256-L268 (via LTS Wiki)
lemma controlling_prime (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ min (a (n+2)) (a (n+3)) ∧ p ∣ a (n+4) ∧
      ∃ i, 1 ≤ i ∧ i ≤ n+4 ∧ a i=p := by
  have share := (selected n).2.2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd share.ne'
  have hctrl := hd.trans (Nat.gcd_dvd_right _ _)
  have hval := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hctrl,hval,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := hist_iff.mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+4,by omega,le_rfl,le_antisymm (prime_eligible hp hp.pos used hctrl dvd_rfl)
      (Nat.le_of_dvd (selected n).1 hval)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L270-L279 (via LTS Wiki)
lemma some_multiple_free (n p : ℕ) (hp : 0 < p) :
    ∃ d, 1 ≤ d ∧ d ≤ n+4 ∧ p*d ∉ terms n := by
  by_contra! h
  have sub : (Finset.Icc 1 (n+4)).image (fun i => p*i) ⊆ (terms n).toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he),length_terms] at hc
  simp at hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L281-L286 (via LTS Wiki)
lemma step_bound {B : ℕ} (bound : ∀ i, 1 ≤ i → (a i).Prime → a i ≤ B) (n : ℕ) :
    a (n+4) ≤ B*(n+4) := by
  obtain ⟨p,hp,hctrl,_,i,hi,_,hei⟩ := controlling_prime n
  obtain ⟨d,hd,hd',hfree⟩ := some_multiple_free n p hp.pos
  have hpb : p ≤ B := hei ▸ bound i hi (hei ▸ hp)
  exact (prime_eligible hp (Nat.mul_pos hp.pos hd) hfree hctrl (dvd_mul_right p d)).trans (Nat.mul_le_mul hpb hd')

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L288-L293 (via LTS Wiki)
lemma different_pairs {i j : ℕ} (h : i < j) :
    min (a (2*i+4)) (a (2*i+5)) ≠ min (a (2*j+4)) (a (2*j+5)) := by
  have left := min_choice (a (2*i+4)) (a (2*i+5))
  have right := min_choice (a (2*j+4)) (a (2*j+5))
  rcases left with hl|hl <;> rcases right with hr|hr <;>
    rw [hl,hr] <;> apply distinct <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L295-L312 (via LTS Wiki)
lemma prime_bound_avoids {B : ℕ} (bound : ∀ i, 1 ≤ i → (a i).Prime → a i ≤ B)
    {L : ℕ} (hL : 0 < L) (cop : B.factorial.Coprime L) :
    ∃ N, ∀ j ≥ N, (min (a (2*j+4)) (a (2*j+5))).Coprime L := by
  obtain ⟨N,hN⟩ := escape L
  refine ⟨N,fun j hj => ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hctrl hdiv
  have high : B < p := by
    by_contra! h
    have hd := Nat.dvd_gcd (Nat.dvd_factorial hp.pos h) hdiv
    rw [cop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have free : p ∉ terms (2*j+2) := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact high.not_ge (he ▸ bound i hi (he ▸ hp))
  have hnext := prime_eligible (n:=2*j+2) hp hp.pos free hctrl dvd_rfl
  exact (hN (2*j+2) (by omega)).not_ge (hnext.trans (Nat.le_of_dvd hL hdiv))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L315-L328 (via LTS Wiki)
lemma unbounded_prime (B : ℕ) : ∃ i, 1 ≤ i ∧ (a i).Prime ∧ B < a i := by
  by_contra! h
  let c := fun j => min (a (2*j+4)) (a (2*j+5))
  have inj : Function.Injective c := by
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (different_pairs hij he).elim
    · exact hij
    · exact (different_pairs hij he.symm).elim
  apply dilation_packing (c:=c) (F:=B.factorial) (C:=4*(B+1)) (Nat.factorial_pos B) inj
  · intro j
    exact (min_le_left _ _).trans ((step_bound h (2*j)).trans (by nlinarith))
  · intro L hL cop
    exact prime_bound_avoids h hL cop

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L330-L337 (via LTS Wiki)
lemma step_prime_controller {n p : ℕ} (hp : p.Prime)
    (hctrl : min (a (n+2)) (a (n+3))=p) : p ∣ a (n+4) := by
  obtain ⟨q,hq,hd,hval,_⟩ := controlling_prime n
  rw [hctrl] at hd
  have he := (Nat.dvd_prime hp).mp hd
  rcases he with he|he
  · exact (hq.ne_one he).elim
  · exact he ▸ hval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L339-L351 (via LTS Wiki)
lemma prime_step_drops {n p : ℕ} (he : a (n+4)=p) (hp : p.Prime) :
    p < min (a (n+2)) (a (n+3)) := by
  obtain ⟨q,hq,hd,hval,_⟩ := controlling_prime n
  rw [he] at hval
  obtain hbad|hqp := (Nat.dvd_prime hp).mp hval
  · exact (hq.ne_one hbad).elim
  subst q
  have pos := (lt_min (good_pairs n).1 (good_pairs n).2)
  apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd)
  intro eq
  rcases min_choice (a (n+2)) (a (n+3)) with h|h
  · exact distinct (i:=n+2) (j:=n+4) (by omega) (by omega) (h.symm.trans (eq.symm.trans he.symm))
  · exact distinct (i:=n+3) (j:=n+4) (by omega) (by omega) (h.symm.trans (eq.symm.trans he.symm))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L354-L358 (via LTS Wiki)
lemma omitted_coprime {m : ℕ} (hm : 0 < m) (miss : ∀ n, m ∉ terms n) :
    ∃ N, ∀ n ≥ N, (min (a (n+2)) (a (n+3))).Coprime m := by
  obtain ⟨N,hN⟩ := escape m
  refine ⟨N,fun n hn => Nat.coprime_of_dvd (fun p hp hd hmdiv => ?_)⟩
  exact (hN n hn).not_ge (prime_eligible hp hm (miss n) hd hmdiv)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L361-L437 (via LTS Wiki)
lemma late_even_control (N : ℕ) : ∃ n ≥ N, 2 ∣ min (a (n+2)) (a (n+3)) := by
  by_contra! odd
  obtain ⟨i,hi,hp,hlarge⟩ := unbounded_prime ((terms (N+3)).sum+2)
  let p := a i
  have hist (j : ℕ) (hj : 1 ≤ j) (hb : j ≤ N+6) : a j < p := by
    have he := entry_le_sum (mem_terms (N+3) j hj (by omega))
    dsimp [p]; omega
  have ilate : N+6 < i := by
    by_contra! hh
    exact (hist i hi hh).false
  obtain ⟨d,hd⟩ : ∃ d, i=d+4 := ⟨i-4,by omega⟩
  have he : a (d+4)=p := congrArg a hd.symm
  have pp : p.Prime := hp
  have pp0 := pp.pos
  have free : 2*p ∉ terms d := by
    intro hh
    obtain ⟨j,hj,hb,hjval⟩ := hist_iff.mp hh
    have jlate : N+6 < j := by
      by_contra! hx
      have := hist j hj hx
      omega
    obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
    obtain ⟨q,hq,hctrl,hval,u,hu,huk,hue⟩ := controlling_prime k
    rw [hjval] at hval
    rcases hq.dvd_mul.mp hval with htwo|hprime
    · rcases (Nat.dvd_prime Nat.prime_two).mp htwo with hbad|hgood
      · exact hq.ne_one hbad
      · exact odd k (by omega) (hgood ▸ hctrl)
    · rcases (Nat.dvd_prime pp).mp hprime with hbad|hgood
      · exact hq.ne_one hbad
      · exact distinct hu (show u < i by omega) (hue.trans hgood)
  have drop := prime_step_drops he pp
  have drop' := drop.trans_le (min_le_right _ _)
  have ctrl₁ : min (a ((d+1)+2)) (a ((d+1)+3))=p := by
    change min (a (d+3)) (a (d+4))=p
    rw [he,min_eq_right drop'.le]
  have free₁ : 2*p ∉ terms (d+1) := by
    change 2*p ∉ next (terms d) :: terms d
    rw [← a_add_four,he]
    simpa [show 2*p ≠ p by omega] using free
  have upper := prime_eligible (n:=d+1) pp (show 0 < 2*p by omega) free₁
    (ctrl₁ ▸ dvd_rfl) (dvd_mul_left p 2)
  have div₁ := step_prime_controller pp ctrl₁
  obtain ⟨k,hk⟩ := div₁
  have val₁ : a (d+5)=2*p := by
    have diff := distinct (i:=d+4) (j:=d+5) (by omega) (by omega)
    rw [he] at diff
    have pos := (selected (d+1)).1
    change a (d+5)=p*k at hk
    change a (d+5) ≤ 2*p at upper
    change 0 < a (d+5) at pos
    have htwo : 2 ≤ k := by
      by_contra! ht
      interval_cases k <;> simp_all
    exact le_antisymm upper (by rw [hk]; have := Nat.mul_le_mul_left p htwo; omega)
  have ctrl₂ : min (a ((d+2)+2)) (a ((d+2)+3))=p := by
    change min (a (d+4)) (a (d+5))=p
    rw [he,val₁,min_eq_left (by omega)]
  obtain ⟨t,ht⟩ := step_prime_controller pp ctrl₂
  change a (d+6)=p*t at ht
  have pos := (selected (d+2)).1
  change 0 < a (d+6) at pos
  have d₁ := distinct (i:=d+4) (j:=d+6) (by omega) (by omega)
  have d₂ := distinct (i:=d+5) (j:=d+6) (by omega) (by omega)
  rw [he] at d₁
  rw [val₁] at d₂
  have hthree : 3 ≤ t := by
    by_contra! hb
    interval_cases t <;> simp_all [mul_comm]
  have bigger : 2*p ≤ a (d+6) := by
    rw [ht]
    have := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
    omega
  apply odd (d+3) (by omega)
  change 2 ∣ min (a (d+5)) (a (d+6))
  rw [val₁,min_eq_left bigger]
  exact dvd_mul_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L439-L449 (via LTS Wiki)
lemma evens_covered {m : ℕ} (hm : 0 < m) (hm2 : 2 ∣ m) : ∃ i, 1 ≤ i ∧ a i=m := by
  by_contra! miss
  have absent (n) : m ∉ terms n := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact miss i hi he
  obtain ⟨N,hN⟩ := omitted_coprime hm absent
  obtain ⟨n,hn,hd⟩ := late_even_control N
  have h := Nat.dvd_gcd hd hm2
  rw [(hN n hn).gcd_eq_one] at h
  exact Nat.prime_two.not_dvd_one h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L451-L455 (via LTS Wiki)
lemma equal_index {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i=a j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (distinct hi h he).elim
  · exact h
  · exact (distinct hj h he.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L458-L496 (via LTS Wiki)
lemma even_minima (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (miss : ∀ d ∈ D, ∀ n, d ∉ terms n) :
    ∃ (c : ℕ → ℕ) (s : ℕ → Bool) (N : ℕ),
      Function.Injective (fun k => (c k,s k)) ∧ (∀ k, c k ≤ 2*(k+1)) ∧
      ∀ k ≥ N, (c k).Coprime (D.prod id) := by
  classical
  have cover (k : ℕ) := evens_covered (m:=2*(k+1)) (by omega) (dvd_mul_right _ _)
  choose i hi he using cover
  let s := fun k => decide (a (i k) ≤ a (i k+1))
  let c := fun k => min (a (i k)) (a (i k+1))
  let v := fun k => i k + (if s k then 0 else 1)
  have val (k) : a (v k)=c k := by
    by_cases hh : a (i k) ≤ a (i k+1)
    · simp [v,s,c,hh]
    · simp [v,s,c,hh,min_eq_right (le_of_not_ge hh)]
  have iv (k) : 1 ≤ v k := (hi k).trans (Nat.le_add_right _ _)
  have hfor (d : ℕ) (hd : d ∈ D) := omitted_coprime (pos d hd) (miss d hd)
  have all : ∃ n₀, ∀ n ≥ n₀, (min (a (n+2)) (a (n+3))).Coprime (D.prod id) := by
    choose! e h using hfor
    refine ⟨D.sup e,fun n hn => Nat.Coprime.prod_right (fun d hd => ?_)⟩
    exact h d hd n ((Finset.le_sup hd).trans hn)
  obtain ⟨n₀,h₀⟩ := all
  refine ⟨c,s,(terms n₀).sum+1,?_,fun k => (min_le_left _ _).trans_eq (he k),?_⟩
  · intro j k hpair
    have hv := equal_index (iv j) (iv k) ((val j).trans ((congrArg Prod.fst hpair).trans (val k).symm))
    have hs : s j=s k := congrArg Prod.snd hpair
    change i j + (if s j then 0 else 1) = i k + (if s k then 0 else 1) at hv
    rw [hs] at hv
    have hh := congrArg a (Nat.add_right_cancel hv)
    rw [he,he] at hh
    omega
  · intro k hk
    have late : n₀+2 ≤ i k := by
      by_contra! hb
      have hle := entry_le_sum (mem_terms n₀ (i k) (hi k) (by omega))
      rw [he] at hle
      omega
    obtain ⟨n,hn,hni⟩ : ∃ n ≥ n₀, i k=n+2 := ⟨i k-2,by omega,by omega⟩
    simpa only [c,hni] using h₀ n hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L500-L557 (via LTS Wiki)
lemma reciprocal_packing (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (c : ℕ → ℕ) (s : ℕ → Bool) (N : ℕ) (inj : Function.Injective (fun k => (c k,s k)))
    (bound : ∀ k, c k ≤ 2*(k+1)) (avoid : ∀ k ≥ N, (c k).Coprime (D.prod id)) :
    ∑ d ∈ D, (1 : ℝ)/d ≤ 4 := by
  classical
  let L := D.prod id
  have hL : 0 < L := Finset.prod_pos (fun d hd => pos d hd)
  have hdvd {d : ℕ} (hd : d ∈ D) : d ∣ L := Finset.dvd_prod_of_mem id hd
  have scaled : (∑ d ∈ D, L/d) ≤ 4*L := by
    let T := 4*N*L+3
    let f := fun d j : ℕ => (c (N+j)*d,s (N+j))
    let block := fun d : ℕ => (Finset.range (T*(L/d))).image (f d)
    have injd {d : ℕ} (hd : d ∈ D) : Function.Injective (f d) := by
      intro a b he
      have hfst : c (N+a)=c (N+b) := Nat.eq_of_mul_eq_mul_right (pos d hd) (congrArg Prod.fst he)
      have hsnd : s (N+a)=s (N+b) := congrArg Prod.snd he
      exact Nat.add_left_cancel (inj (Prod.ext hfst hsnd))
    have recover {d : ℕ} (hd : d ∈ D) (j : ℕ) : ((f d j).1).gcd L=d :=
      Nat.gcd_mul_of_coprime_of_dvd (avoid (N+j) (Nat.le_add_right _ _)) (hdvd hd)
    have disj : (D : Set ℕ).PairwiseDisjoint block := by
      intro d hd e he hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,_,hx⟩ := Finset.mem_image.mp hx
      obtain ⟨k,_,hy⟩ := Finset.mem_image.mp hy
      exact hne ((recover hd j).symm.trans ((congrArg (fun p : ℕ × Bool => p.1.gcd L) (hx.trans hy.symm)).trans (recover he k)))
    let box := Finset.range (2*(N*L + T*L)+1) ×ˢ (Finset.univ : Finset Bool)
    have sub : D.biUnion block ⊆ box := by
      apply Finset.biUnion_subset.mpr
      intro d hd x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_univ _⟩
      have hj' := Finset.mem_range.mp hj
      have h1 := Nat.mul_le_mul_right d (bound (N+j))
      have h2 := Nat.mul_le_mul_right d (show j+1 ≤ T*(L/d) by omega)
      have h3 := Nat.mul_le_mul_left N (Nat.le_of_dvd hL (hdvd hd))
      have h4 : T*(L/d)*d=T*L := by rw [Nat.mul_assoc,Nat.div_mul_cancel (hdvd hd)]
      change c (N+j)*d < 2*(N*L+T*L)+1
      nlinarith only [h1,h2,h3,h4]
    have hc := Finset.card_le_card sub
    rw [Finset.card_biUnion disj] at hc
    have block_card {d : ℕ} (hd : d ∈ D) : (block d).card = T*(L/d) := by
      simp only [block,Finset.card_image_of_injective _ (injd hd),Finset.card_range]
    simp only [box,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool] at hc
    rw [Finset.sum_congr rfl (fun d hd => block_card hd),← Finset.mul_sum] at hc
    by_contra! gt
    have hh := Nat.mul_le_mul_left T (show 4*L+1 ≤ ∑ d ∈ D, L/d by omega)
    dsimp only [T] at hh hc
    nlinarith only [hh,hc]
  have cast_bound : (∑ d ∈ D, ((L/d : ℕ) : ℝ)) ≤ 4*(L:ℝ) := by exact_mod_cast scaled
  have hmul : (L:ℝ) * (∑ d ∈ D, (1 : ℝ)/d) = ∑ d ∈ D, ((L/d : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.cast_div (hdvd hd) (by exact_mod_cast (pos d hd).ne')]
    ring
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  nlinarith only [hmul,cast_bound,hp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a352968.R2.lean#L560-L567 (via LTS Wiki)
lemma missing_reciprocal_bound (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (miss : ∀ d ∈ D, ∀ i, 1 ≤ i → a i ≠ d) : ∑ d ∈ D, (1 : ℝ)/d ≤ 4 := by
  have absent (d : ℕ) (hd : d ∈ D) (n : ℕ) : d ∉ terms n := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact miss d hd i hi he
  obtain ⟨c,s,N,inj,bound,avoid⟩ := even_minima D pos absent
  exact reciprocal_packing D pos c s N inj bound avoid

end OMA.Cover352968

namespace OMA.Cover352968
open OMA.S_oeis_a352968 Filter

def Hit (m : ℕ) : Prop := ∃ i, 1 ≤ i ∧ a i = m

/-- Multiplying a large prime by any of three fixed constants can be done
simultaneously inside the range. Otherwise the missing values would have
divergent reciprocal sum. -/
lemma three_hits (A B C N : ℕ) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    ∃ q : ℕ, q.Prime ∧ N ≤ q ∧ Hit (A*q) ∧ Hit (B*q) ∧ Hit (C*q) := by
  classical
  let S := fun d : ℕ => 0 < d ∧ ∀ i, 1 ≤ i → a i ≠ d
  let f := fun d : ℕ => if S d then (1 : ℝ)/d else 0
  have fpos (d : ℕ) : 0 ≤ f d := by dsimp [f]; split <;> positivity
  have total : Summable f := by
    apply summable_of_sum_le (c:=4) fpos
    intro D
    have pos (d) (hd : d ∈ D.filter S) := (Finset.mem_filter.mp hd).2.1
    have miss (d) (hd : d ∈ D.filter S) := (Finset.mem_filter.mp hd).2.2
    simpa only [f,Finset.sum_filter] using missing_reciprocal_bound (D.filter S) pos miss
  let g := fun c q : ℕ => (c:ℝ) * f (c*q)
  have gp (c q : ℕ) : 0 ≤ g c q := mul_nonneg (by positivity) (fpos _)
  have gs (c : ℕ) (h : 0 < c) : Summable (g c) := by
    have hinj : Function.Injective (fun q => c*q) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left h he
    exact (total.comp_injective hinj).mul_left _
  have gm (c q : ℕ) (h : 0 < c) (h' : 0 < q) (hm : ¬ Hit (c*q)) :
      g c q = (1:ℝ)/q := by
    have hs : S (c*q) := ⟨Nat.mul_pos h h', fun i hi he => hm ⟨i,hi,he⟩⟩
    simp only [g,f,if_pos hs,Nat.cast_mul]
    field_simp
  let e := fun q : ℕ => if q < N then (1:ℝ)/q else 0
  have es : Summable e := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro q hq
    simp only [Finset.mem_range] at hq
    exact if_neg hq
  by_contra hnone
  apply not_summable_one_div_on_primes
  refine Summable.of_nonneg_of_le (fun q => Set.indicator_nonneg (fun _ _ => by positivity) q)
    ?_ (((es.add (gs A ha)).add (gs B hb)).add (gs C hc))
  intro q
  have h1 := gp A q
  have h2 := gp B q
  have h3 := gp C q
  have h0 : 0 ≤ e q := by dsimp [e]; split <;> positivity
  by_cases hp : q.Prime
  · rw [Set.indicator_of_mem (show q ∈ {p : ℕ | p.Prime} from hp)]
    by_cases small : q < N
    · have := show e q = (1:ℝ)/q from if_pos small
      linarith
    by_cases hA : Hit (A*q)
    · by_cases hB : Hit (B*q)
      · have hC : ¬ Hit (C*q) := fun H => hnone ⟨q,hp,le_of_not_gt small,hA,hB,H⟩
        linarith [gm C q hc hp.pos hC]
      · linarith [gm B q hb hp.pos hB]
    · linarith [gm A q ha hp.pos hA]
  · rw [Set.indicator_of_notMem (show q ∉ {p : ℕ | p.Prime} from hp)]
    linarith

end OMA.Cover352968

/-! Two products of powers of distinct primes in every sufficiently large
fixed-ratio interval. The proof uses a finite pigeonhole argument on
normalized powers and a chain exchanging one factor at a time. -/
namespace PermMesh

private lemma close_products {p r d D : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (hd : 0 < d) (hD : d < D) :
    ∃ a b c e : ℕ, 0 < a ∧ 0 < c ∧
      r^a*p^b < r^c*p^e ∧ d*(r^c*p^e) < D*(r^a*p^b) := by
  let x (i : ℕ) := r^(i+1)
  let k (i : ℕ) := Nat.log p (x i)
  let y (i : ℕ) := p^(k i)
  have xp (i : ℕ) : 0 < x i := pow_pos hr.pos _
  have yp (i : ℕ) : 0 < y i := pow_pos hp.pos _
  have yx (i : ℕ) : y i ≤ x i := Nat.pow_log_le_self p (xp i).ne'
  have bound (i : ℕ) : d*x i / y i < d*p := by
    apply (Nat.div_lt_iff_lt_mul (yp i)).mpr
    have h := Nat.lt_pow_succ_log_self hp.one_lt (x i)
    rw [pow_succ'] at h
    rw [mul_assoc]
    exact (Nat.mul_lt_mul_left hd).mpr h
  let f (i : ℕ) : Fin (d*p) := ⟨_, bound i⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have eq : d*x i/y i = d*x j/y j := congrArg Fin.val he
  have close (s t : ℕ) (h : d*x s/y s = d*x t/y t) :
      d*(x s*y t) < D*(x t*y s) := by
    have h1 := Nat.lt_mul_div_succ (d*x s) (yp s)
    rw [h] at h1
    have h2 : (d*x t/y t+1)*y t ≤ D*x t := by
      rw [add_mul, one_mul]
      calc
        _ ≤ d*x t + x t := Nat.add_le_add (Nat.div_mul_le_self _ _) (yx t)
        _ = (d+1)*x t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hD
    calc
      _ = d*x s*y t := by ring
      _ < y s*(d*x t/y t+1)*y t := (Nat.mul_lt_mul_right (yp t)).mpr h1
      _ = (d*x t/y t+1)*y t*y s := by ring
      _ ≤ D*x t*y s := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  have different : x i*y j ≠ x j*y i := by
    intro h
    have factor (s t : ℕ) : (x s*y t).factorization r = s+1 := by
      rw [Nat.factorization_mul (xp s).ne' (yp t).ne', Finsupp.add_apply]
      have hnr : ¬r ∣ p := fun heq => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp heq).symm
      simp [x,y,Nat.factorization_pow,hr.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hnr]
    exact hij (Nat.succ.inj ((factor i j).symm.trans
      ((congrArg (fun z : ℕ => z.factorization r) h).trans (factor j i))))
  rcases lt_or_gt_of_ne different with lt|gt
  · exact ⟨i+1,k j,j+1,k i,by omega,by omega,lt,close j i eq.symm⟩
  · exact ⟨j+1,k i,i+1,k j,by omega,by omega,gt,close i j eq⟩

private lemma straddle {x u v n : ℕ} (hu : u^n ≤ x) (hv : x < v^n) :
    ∃ i j : ℕ, u^i*v^j*u ≤ x ∧ x < u^i*v^j*v := by
  have H : ∃ j : ℕ, x < u^(n-j)*v^j := ⟨n,by simpa using hv⟩
  have bound : Nat.find H ≤ n := Nat.find_min' H (by simpa using hv)
  have h := Nat.find_spec H
  have pos : Nat.find H ≠ 0 := by
    intro he
    rw [he] at h
    exact hu.not_gt (by simpa using h)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have low := not_lt.mp (Nat.find_min H (show j < Nat.find H by omega))
  refine ⟨n-(j+1),j,?_,?_⟩
  · rw [show n-j = n-(j+1)+1 by omega, pow_succ] at low
    rwa [mul_right_comm] at low
  · rw [hj,pow_succ v] at h
    simpa only [mul_assoc] using h

private lemma one_between {p r d D : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (hd : 0 < d) (hD : d < D) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∃ a b : ℕ, 0 < a ∧ d*q < 2*(r^a*p^b) ∧ 2*(r^a*p^b) < D*q := by
  obtain ⟨a,b,c,e,ha,hc,lt,close⟩ := close_products hp hr hne hd hD
  let u := r^a*p^b
  let v := r^c*p^e
  have hu : 1 < u := by
    have h1 : r ≤ r^a := by simpa using Nat.pow_le_pow_right hr.pos ha
    exact hr.one_lt.trans_le (h1.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos b)))
  have huQ : (0 : ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  have hvQ : (1 : ℚ) < (v : ℚ)/u := by
    rw [one_lt_div huQ]
    exact_mod_cast (show u < v from lt)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (u : ℚ) hvQ
  refine ⟨2*u^N,?_⟩
  intro q hq
  let x := d*q/2
  have hlarge : 2*u^N ≤ d*q := hq.trans (Nat.le_mul_of_pos_left _ hd)
  have hNx : u^N ≤ x := by unfold x; omega
  have xp : 0 < x := lt_of_lt_of_le (pow_pos (by omega : 0 < u) _) hNx
  let n := Nat.log u x
  have hn : N ≤ n := Nat.le_log_of_pow_le hu hNx
  have hn' : (u : ℚ) < ((v : ℚ)/u)^n := hN.trans_le (pow_le_pow_right₀ hvQ.le hn)
  rw [div_pow,lt_div_iff₀ (pow_pos huQ _),← pow_succ'] at hn'
  have high : x < v^n := (Nat.lt_pow_succ_log_self hu x).trans (by exact_mod_cast hn')
  obtain ⟨i,j,low,high'⟩ := straddle (Nat.pow_log_le_self u xp.ne') high
  let t := u^i*v^j
  have tp : 0 < t := Nat.pos_of_ne_zero (by
    intro h
    change x < t*v at high'
    simp [h] at high')
  change t*u ≤ d*q/2 at low
  have upper : 2*(t*v) < D*q := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    calc
      _ = 2*t*(d*v) := by ring
      _ < 2*t*(D*u) := (Nat.mul_lt_mul_left (by omega : 0 < 2*t)).mpr close
      _ = D*(2*(t*u)) := by ring
      _ ≤ D*(d*q) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have eq : r^(a*i+c*j+c)*p^(b*i+e*j+e) = t*v := by
    simp only [t,u,v,pow_add,pow_mul,mul_pow]
    ring
  refine ⟨a*i+c*j+c,b*i+e*j+e,by omega,?_⟩
  rw [eq]
  change d*q/2 < t*v at high'
  exact ⟨by omega,upper⟩

theorem two_between {p r d D : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hd : 0 < d) (hD : d < D) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∃ a b c e : ℕ, 0 < a ∧ 0 < c ∧
      d*q < r^a*p^b ∧ r^a*p^b < r^c*p^e ∧ r^c*p^e < D*q := by
  obtain ⟨M,hM⟩ := one_between hp hr hne (d:=2*d) (D:=d+D) (by omega) (by omega)
  obtain ⟨N,hN⟩ := one_between hp hr hne (d:=d+D) (D:=2*D) (by omega) (by omega)
  refine ⟨max M N,?_⟩
  intro q hq
  obtain ⟨a,b,ha,l1,h1⟩ := hM q ((le_max_left _ _).trans hq)
  obtain ⟨c,e,hc,l2,h2⟩ := hN q ((le_max_right _ _).trans hq)
  refine ⟨a,b,c,e,ha,hc,?_,by omega,?_⟩
  · rw [mul_assoc] at l1
    omega
  · rw [mul_assoc] at h2
    omega

end PermMesh


namespace OMA.Cover352968
open OMA.S_oeis_a352968 Filter

noncomputable def driver (n : ℕ) := min (a (n+2)) (a (n+3))

def Avoid (p N : ℕ) : Prop := ∀ n ≥ N, ¬ p ∣ driver n

lemma driver_mem (n : ℕ) : driver n = a (n+2) ∨ driver n = a (n+3) :=
  min_choice _ _

lemma prime_factor_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) :
    p = q := ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one

/-- If the next output jumps over a product supported on r and an avoided
prime p, this product must be the immediately preceding term. Indeed it
could only have been chosen through r, hence after the current driver. -/
lemma jumped {p r N n b c : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hv : Avoid p N) (large : (terms N).sum < driver n) (hd : r ∣ driver n)
    (hb : 0 < b) (lo : driver n < r^b*p^c) (hi : r^b*p^c < a (n+4)) :
    a (n+3) = r^b*p^c := by
  have hpos : 0 < driver n := Nat.zero_le _ |>.trans_lt large
  have hused : r^b*p^c ∈ terms n := by
    by_contra hu
    exact hi.not_ge (prime_eligible hr (hpos.trans lo) hu hd
      (dvd_mul_of_dvd_left (dvd_pow_self r hb.ne') _))
  obtain ⟨j,hj,hjn,he⟩ := hist_iff.mp hused
  have late : N+3 < j := by
    by_contra! h
    have small := entry_le_sum (mem_terms N j hj h)
    rw [he] at small
    exact (large.trans lo).not_ge small
  obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
  have hk : N ≤ k := by omega
  obtain ⟨s,hs,hctrl,hout,_⟩ := controlling_prime k
  rw [he] at hout
  have hsr : s = r := by
    rcases hs.dvd_mul.mp hout with h | h
    · exact prime_factor_eq hs hr (hs.dvd_of_dvd_pow h)
    · have hsp := prime_factor_eq hs hp (hs.dvd_of_dvd_pow h)
      exact (hv k hk (hsp ▸ hctrl)).elim
  subst s
  have prev : driver n ∈ terms k := by
    by_contra h
    have bound := prime_eligible hr hpos h hctrl hd
    rw [he] at bound
    exact lo.not_ge bound
  obtain ⟨i,hi',hki,hei⟩ := hist_iff.mp prev
  have back : n+2 ≤ i := by
    rcases driver_mem n with h|h
    · have := equal_index hi' (show 1 ≤ n+2 by omega) (hei.trans h)
      omega
    · have := equal_index hi' (show 1 ≤ n+3 by omega) (hei.trans h)
      omega
  exact (congrArg a (show n+3=k+4 by omega)).trans he

end OMA.Cover352968

namespace OMA.Cover352968
open OMA.S_oeis_a352968 Filter

/-- A fixed nontrivial multiplier of q cannot drive a larger fixed
multiple of q. Two intermediate products would have to occupy one slot. -/
lemma no_jump {p N : ℕ} (hp : p.Prime) (hv : Avoid p N) (D : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ d ∈ Finset.range D, 1 < d → ∀ n,
      N ≤ n → driver n = d*q → a (n+4) ≠ D*q := by
  refine (eventually_all_finset (Finset.range D)).mpr ?_
  intro d hd
  by_cases nontriv : 1 < d
  · obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd nontriv.ne'
    by_cases same : p = r
    · refine Eventually.of_forall fun q _ n hn he _ => hv n hn ?_
      rw [he,same]
      exact dvd_mul_of_dvd_left hrd _
    obtain ⟨B,hB⟩ := PermMesh.two_between hp hr same (by omega : 0 < d)
      (Finset.mem_range.mp hd)
    filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (terms N).sum] with q hq hlarge
    intro _ n _ he hx
    have big : (terms N).sum < driver n := by
      rw [he]
      exact hlarge.trans_le (Nat.le_mul_of_pos_left q (by omega))
    have dr : r ∣ driver n := he.symm ▸ dvd_mul_of_dvd_left hrd q
    obtain ⟨b,c,f,g,hb,hf,hlo,hmid,hhi⟩ := hB q hq
    rw [← he] at hlo
    rw [← hx] at hhi
    have h₁ := jumped hp hr hv big dr hb hlo (hmid.trans hhi)
    have h₂ := jumped hp hr hv big dr hf (hlo.trans hmid) hhi
    exact hmid.ne (h₁.symm.trans h₂)
  · exact Eventually.of_forall fun _ h => (nontriv h).elim

/-- A late p^k q term must be driven by q itself. Its driver contains q
since p is avoided, and is smaller than the term since otherwise the next
driver would be the term itself. -/
lemma forced {p N : ℕ} (hp : p.Prime) (hv : Avoid p N) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ q : ℕ in atTop, q.Prime → Hit (p^k*q) →
      ∃ n, driver n = q ∧ a (n+4) = p^k*q := by
  filter_upwards [no_jump hp hv (p^k), eventually_gt_atTop (terms N).sum] with q hj hq
  rintro hprime ⟨i,hi,he⟩
  have late : N+3 < i := by
    by_contra! small
    have bound := entry_le_sum (mem_terms N i hi small)
    rw [he] at bound
    exact hq.not_ge ((Nat.le_mul_of_pos_left q (pow_pos hp.pos k)).trans bound)
  obtain ⟨n,rfl⟩ : ∃ n, i=n+4 := ⟨i-4,by omega⟩
  have hn : N ≤ n := by omega
  obtain ⟨s,hs,hd,hout,_⟩ := controlling_prime n
  rw [he] at hout
  have dq : q ∣ driver n := by
    rcases hs.dvd_mul.mp hout with h | h
    · have hsp := prime_factor_eq hs hp (hs.dvd_of_dvd_pow h)
      exact (hv n hn (hsp ▸ hd)).elim
    · have hsq := prime_factor_eq hs hprime h
      exact hsq ▸ hd
  have smaller : driver n < p^k*q := by
    by_contra! ge
    have prev : a (n+4) ≤ a (n+3) := he.symm ▸ ge.trans (min_le_right _ _)
    apply hv (n+1) (by omega)
    change p ∣ min (a (n+3)) (a (n+4))
    rw [min_eq_right prev,he]
    exact dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') _
  obtain ⟨d,hdq⟩ := dq
  rw [mul_comm] at hdq
  have less : d < p^k := by
    rw [hdq] at smaller
    exact lt_of_mul_lt_mul_right smaller (Nat.zero_le q)
  have dpos : d ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hdq
    have pos : 1 < driver n := lt_min (good_pairs n).1 (good_pairs n).2
    omega
  have one : d = 1 := by
    by_contra h
    exact hj d (Finset.mem_range.mpr less) (by omega) n hn hdq he
  exact ⟨n,by simpa only [one,one_mul] using hdq,he⟩

lemma driver_near {i j : ℕ} (he : driver i = driver j) : i ≤ j+1 ∧ j ≤ i+1 := by
  rcases driver_mem i with h|h <;> rcases driver_mem j with g|g <;>
    rw [h,g] at he <;> have := equal_index (by omega) (by omega) he <;> omega

theorem cover : ∀ m, 1 ≤ m → Hit m := by
  intro m hm
  by_contra miss
  have absent (n : ℕ) : m ∉ terms n := by
    intro h
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp h
    exact miss ⟨i,hi,he⟩
  have big : m ≠ 1 := fun h => miss ⟨1,by decide,a_one.trans h.symm⟩
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd big
  obtain ⟨N,hN⟩ := omitted_coprime hm absent
  have avoid : Avoid p N := by
    intro n hn hd
    have h := Nat.dvd_gcd hd hdiv
    change p ∣ (min (a (n+2)) (a (n+3))).gcd m at h
    rw [(hN n hn).gcd_eq_one] at h
    exact hp.not_dvd_one h
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (((forced hp avoid 1 (by decide)).and (forced hp avoid 2 (by decide))).and
      (forced hp avoid 3 (by decide)))
  obtain ⟨q,hq,hk,h₁,h₂,h₃⟩ := three_hits (p^1) (p^2) (p^3) K
    (pow_pos hp.pos _) (pow_pos hp.pos _) (pow_pos hp.pos _)
  obtain ⟨⟨f₁,f₂⟩,f₃⟩ := hK q hk
  obtain ⟨i,hi,ei⟩ := f₁ hq h₁
  obtain ⟨j,hj,ej⟩ := f₂ hq h₂
  obtain ⟨l,hl,el⟩ := f₃ hq h₃
  have ij := driver_near (hi.trans hj.symm)
  have il := driver_near (hi.trans hl.symm)
  have jl := driver_near (hj.trans hl.symm)
  have h₁₂ : a (i+4) < a (j+4) := by
    rw [ei,ej]
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt (by decide)) hq.pos
  have h₂₃ : a (j+4) < a (l+4) := by
    rw [ej,el]
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt (by decide)) hq.pos
  have ne₁ : i ≠ j := by rintro rfl; exact (lt_irrefl _ h₁₂)
  have ne₂ : j ≠ l := by rintro rfl; exact (lt_irrefl _ h₂₃)
  have ne₃ : i ≠ l := by rintro rfl; exact (lt_irrefl _ (h₁₂.trans h₂₃))
  omega

end OMA.Cover352968

theorem OMA.solution : OMA.R_oeis_a352968_R1.H2 := by
  exact OMA.Cover352968.cover
