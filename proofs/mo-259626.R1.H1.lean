import OMAReductions.R_mo_259626_R1
import Mathlib

lemma mo259626_interval (A : Finset ℤ)
    (hA : ∀ a ∈ A, ∀ c ∈ A, ∀ b, a ≤ b → b ≤ c → b ∈ A) (q : ℤ) (hq : 0 < q) (r r' : ℤ) :
    ((A.filter (fun x => x ≡ r [ZMOD q])).card : ℤ) ≤
      (A.filter (fun x => x ≡ r' [ZMOD q])).card + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, M, rfl⟩ : ∃ m M, A = Finset.Ioc m M := by
    refine ⟨A.min' hne - 1, A.max' hne, ?_⟩
    ext x
    simp only [Finset.mem_Ioc]
    constructor
    · intro hx
      have := A.min'_le x hx
      exact ⟨by omega, A.le_max' x hx⟩
    · rintro ⟨h1, h2⟩
      exact hA _ (A.min'_mem hne) _ (A.max'_mem hne) x (by omega) h2
  rw [Int.Ioc_filter_modEq_card _ _ hq, Int.Ioc_filter_modEq_card _ _ hq]
  have h1 := Int.floor_le (((M:ℚ) - r) / q)
  have h2 := Int.lt_floor_add_one (((m:ℚ) - r) / q)
  have h3 := Int.lt_floor_add_one (((M:ℚ) - r') / q)
  have h4 := Int.floor_le (((m:ℚ) - r') / q)
  have e : ((M:ℚ) - r) / q - ((m:ℚ) - r) / q = ((M:ℚ) - r') / q - ((m:ℚ) - r') / q := by ring
  have h5 : ((⌊((M:ℚ) - r) / q⌋ - ⌊((m:ℚ) - r) / q⌋ : ℤ) : ℚ)
      < ((⌊((M:ℚ) - r') / q⌋ - ⌊((m:ℚ) - r') / q⌋ + 2 : ℤ) : ℚ) := by
    push_cast; linarith
  have key : ⌊((M:ℚ) - r) / q⌋ - ⌊((m:ℚ) - r) / q⌋
      < ⌊((M:ℚ) - r') / q⌋ - ⌊((m:ℚ) - r') / q⌋ + 2 := by exact_mod_cast h5
  refine max_le ?_ ?_
  · have := le_max_left (⌊((M:ℚ) - r') / q⌋ - ⌊((m:ℚ) - r') / q⌋) 0
    omega
  · have := le_max_right (⌊((M:ℚ) - r') / q⌋ - ⌊((m:ℚ) - r') / q⌋) 0
    omega

lemma mo259626_mem_ball (k R : ℕ) (u : Fin k → ℤ) :
    u ∈ OMA.S_mo_259626.ball k R ↔
      (∀ i, -(R:ℤ) ≤ u i ∧ u i ≤ R) ∧ ∑ i, (u i)^2 ≤ (R:ℤ)^2 := by
  unfold OMA.S_mo_259626.ball
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

lemma mo259626_sum_sq_update {k : ℕ} (w : Fin k → ℤ) (j : Fin k) (x : ℤ) :
    ∑ i, (Function.update w j x i)^2 = x^2 + ∑ i ∈ Finset.univ.erase j, (w i)^2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  · rw [Function.update_self]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

noncomputable def mo259626_N (k R q : ℕ) (g : Fin k → Fin q) : ℕ :=
  ((OMA.S_mo_259626.ball k R).filter
    (fun u => ∀ i, u i ≡ ((g i : ℕ) : ℤ) [ZMOD (q:ℤ)])).card

noncomputable def mo259626_W (k R : ℕ) (j : Fin k) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun i => if i = j then ({0} : Finset ℤ) else Finset.Icc (-(R:ℤ)) R)

noncomputable def mo259626_B (k R q : ℕ) (j : Fin k) (g : Fin k → Fin q) (w : Fin k → ℤ) :
    Finset ℤ :=
  (Finset.Icc (-(R:ℤ)) R).filter (fun x => Function.update w j x ∈ OMA.S_mo_259626.ball k R ∧
    ∀ i, i ≠ j → w i ≡ ((g i : ℕ) : ℤ) [ZMOD (q:ℤ)])

lemma mo259626_W_card (k R : ℕ) (j : Fin k) :
    (mo259626_W k R j).card = (2*R+1)^(k-1) := by
  have hc : (Finset.Icc (-(R:ℤ)) R).card = 2*R+1 := by rw [Int.card_Icc]; omega
  have h : ∀ i ∈ (Finset.univ.erase j),
      (if i = j then ({0} : Finset ℤ) else Finset.Icc (-(R:ℤ)) R).card = 2*R+1 := by
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi), hc]
  rw [mo259626_W, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Finset.prod_congr rfl h]
  simp

lemma mo259626_W_zero (k R : ℕ) (j : Fin k) (w : Fin k → ℤ) (hw : w ∈ mo259626_W k R j) :
    w j = 0 := by
  have := (Fintype.mem_piFinset.1 hw) j
  simpa using this

lemma mo259626_pi_mem (k R : ℕ) (j : Fin k) (u : Fin k → ℤ)
    (hu : u ∈ OMA.S_mo_259626.ball k R) : Function.update u j 0 ∈ mo259626_W k R j := by
  rw [mo259626_W, Fintype.mem_piFinset]
  intro i
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne h, Finset.mem_Icc]
    exact ((mo259626_mem_ball k R u).1 hu).1 i

lemma mo259626_B_convex (k R q : ℕ) (j : Fin k) (g : Fin k → Fin q) (w : Fin k → ℤ) :
    ∀ a ∈ mo259626_B k R q j g w, ∀ c ∈ mo259626_B k R q j g w, ∀ b, a ≤ b → b ≤ c →
      b ∈ mo259626_B k R q j g w := by
  intro a ha c hc b hab hbc
  simp only [mo259626_B, Finset.mem_filter, Finset.mem_Icc, mo259626_mem_ball,
    mo259626_sum_sq_update] at ha hc ⊢
  obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩, ha5⟩ := ha
  obtain ⟨⟨hc1, hc2⟩, ⟨hc3, hc4⟩, hc5⟩ := hc
  refine ⟨⟨by omega, by omega⟩, ⟨?_, ?_⟩, ha5⟩
  · intro i
    by_cases h : i = j
    · subst h
      rw [Function.update_self]
      omega
    · have := ha3 i
      rw [Function.update_of_ne h] at this ⊢
      exact this
  · have : b^2 ≤ a^2 ∨ b^2 ≤ c^2 := by
      rcases le_total 0 b with hb | hb
      · right; nlinarith
      · left; nlinarith
    rcases this with h | h <;> linarith

lemma mo259626_fiber (k R q : ℕ) (j : Fin k) (g h : Fin k → Fin q)
    (hgh : ∀ i, i ≠ j → g i = h i) (w : Fin k → ℤ) (hw : w j = 0) :
    (((OMA.S_mo_259626.ball k R).filter
      (fun u => ∀ i, u i ≡ ((h i : ℕ) : ℤ) [ZMOD (q:ℤ)])).filter
        (fun u => Function.update u j 0 = w)).card =
    ((mo259626_B k R q j g w).filter (fun x => x ≡ ((h j : ℕ) : ℤ) [ZMOD (q:ℤ)])).card := by
  apply Finset.card_bij (fun u _ => u j)
  · intro u hu
    simp only [Finset.mem_filter, mo259626_B, Finset.mem_Icc] at hu ⊢
    obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
    have hub := ((mo259626_mem_ball k R u).1 hu1).1 j
    refine ⟨⟨hub, ?_, ?_⟩, hu2 j⟩
    · rw [← hu3, Function.update_idem, Function.update_eq_self]
      exact hu1
    · intro i hi
      rw [← hu3, Function.update_of_ne hi, hgh i hi]
      exact hu2 i
  · intro u hu u' hu' e
    simp only [Finset.mem_filter] at hu hu'
    have h2 := hu.2.trans hu'.2.symm
    funext i
    by_cases hi : i = j
    · subst hi; exact e
    · have h3 := congrFun h2 i
      rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h3
  · intro x hx
    simp only [Finset.mem_filter, mo259626_B, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2, hx3⟩, hx4⟩ := hx
    refine ⟨Function.update w j x, ?_, by simp⟩
    simp only [Finset.mem_filter]
    refine ⟨⟨hx2, ?_⟩, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self]
        exact hx4
      · rw [Function.update_of_ne hi, ← hgh i hi]
        exact hx3 i hi
    · rw [Function.update_idem]
      exact Function.update_eq_iff.2 ⟨hw.symm, fun _ _ => rfl⟩

lemma mo259626_swap (k R q : ℕ) (hq : 0 < q) (j : Fin k) (g g' : Fin k → Fin q)
    (hgg : ∀ i, i ≠ j → g i = g' i) :
    (mo259626_N k R q g : ℤ) ≤ mo259626_N k R q g' + (2*(R:ℤ)+1)^(k-1) := by
  have e1 : ∀ h : Fin k → Fin q, (∀ i, i ≠ j → g i = h i) →
      (mo259626_N k R q h : ℤ) = ∑ w ∈ mo259626_W k R j,
        (((mo259626_B k R q j g w).filter
          (fun x => x ≡ ((h j : ℕ) : ℤ) [ZMOD (q:ℤ)])).card : ℤ) := by
    intro h hh
    unfold mo259626_N
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u => Function.update u j 0)
      (t := mo259626_W k R j)
      (fun u hu => mo259626_pi_mem k R j u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1)]
    push_cast
    apply Finset.sum_congr rfl
    intro w hw
    rw [mo259626_fiber k R q j g h hh w (mo259626_W_zero k R j w hw)]
  have hW : ((mo259626_W k R j).card : ℤ) = (2*(R:ℤ)+1)^(k-1) := by
    rw [mo259626_W_card]; push_cast; ring
  have h2 := Finset.sum_le_sum (s := mo259626_W k R j) (fun w _ =>
    mo259626_interval (mo259626_B k R q j g w) (mo259626_B_convex k R q j g w) (q:ℤ)
      (by exact_mod_cast hq) ((g j : ℕ) : ℤ) ((g' j : ℕ) : ℤ))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  rw [hW] at h2
  rw [e1 g (fun _ _ => rfl), e1 g' hgg]
  exact h2

lemma mo259626_hybrid (k R q : ℕ) (hq : 0 < q) (s : Finset (Fin k)) :
    ∀ g h : Fin k → Fin q, (∀ i, i ∉ s → g i = h i) →
      (mo259626_N k R q g : ℤ) ≤ mo259626_N k R q h + s.card * (2*(R:ℤ)+1)^(k-1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g h hgh
    have : g = h := funext fun i => hgh i (by simp)
    subst this
    simp
  | insert j s hj ih =>
    intro g h hgh
    have h1 := mo259626_swap k R q hq j g (Function.update g j (h j))
      (fun i hi => (Function.update_of_ne hi _ _).symm)
    have h2 := ih (Function.update g j (h j)) h (fun i hi => by
      by_cases e : i = j
      · subst e; simp
      · rw [Function.update_of_ne e]
        exact hgh i (by simp [e, hi]))
    rw [Finset.card_insert_of_notMem hj]
    push_cast
    linarith

lemma mo259626_D (k R q : ℕ) (hq : 0 < q) (g h : Fin k → Fin q) :
    |(mo259626_N k R q g : ℤ) - mo259626_N k R q h| ≤
      (k:ℤ) * ((q:ℤ) - 1) * (2*(R:ℤ)+1)^(k-1) := by
  rcases Nat.lt_or_ge q 2 with h1 | h2
  · have : q = 1 := by omega
    subst this
    have : g = h := Subsingleton.elim _ _
    subst this
    simp
  · have a := mo259626_hybrid k R q hq Finset.univ g h (by simp)
    have b := mo259626_hybrid k R q hq Finset.univ h g (by simp)
    simp only [Finset.card_univ, Fintype.card_fin] at a b
    have hP : (0:ℤ) ≤ (k:ℤ) * (2*(R:ℤ)+1)^(k-1) := by positivity
    have hq' : (2:ℤ) ≤ q := by exact_mod_cast h2
    have : (k:ℤ) * (2*(R:ℤ)+1)^(k-1) ≤ (k:ℤ) * ((q:ℤ)-1) * (2*(R:ℤ)+1)^(k-1) := by
      nlinarith
    rw [abs_le]
    constructor <;> linarith

lemma mo259626_key {ι : Type*} [Fintype ι] (N : ι → ℤ) (M : ℤ)
    (D : ∀ g h, |N g - N h| ≤ M) (G : Finset ι) :
    |(Fintype.card ι : ℤ) * ∑ g ∈ G, N g - (G.card : ℤ) * ∑ h, N h| ≤
      Fintype.card ι * G.card * M := by
  have e : (Fintype.card ι : ℤ) * ∑ g ∈ G, N g - (G.card : ℤ) * ∑ h, N h =
      ∑ g ∈ G, ∑ h, (N g - N h) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.mul_sum]
  rw [e]
  calc |∑ g ∈ G, ∑ h, (N g - N h)| ≤ ∑ g ∈ G, |∑ h, (N g - N h)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ G, ∑ h, |N g - N h| :=
        Finset.sum_le_sum (fun g _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _g ∈ G, ∑ _h : ι, M :=
        Finset.sum_le_sum (fun g _ => Finset.sum_le_sum (fun h _ => D g h))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

def mo259626_res (q : ℕ) (hq : 0 < q) (x : ℤ) : Fin q :=
  ⟨(x % (q:ℤ)).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (q:ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0:ℤ) < q)
    omega⟩

lemma mo259626_res_val (q : ℕ) (hq : 0 < q) (x : ℤ) :
    (((mo259626_res q hq x : Fin q) : ℕ) : ℤ) = x % (q:ℤ) := by
  have h1 := Int.emod_nonneg x (by omega : (q:ℤ) ≠ 0)
  simp only [mo259626_res]
  exact Int.toNat_of_nonneg h1

lemma mo259626_res_eq_iff (q : ℕ) (hq : 0 < q) (x : ℤ) (a : Fin q) :
    mo259626_res q hq x = a ↔ x ≡ ((a : ℕ) : ℤ) [ZMOD (q:ℤ)] := by
  constructor
  · rintro rfl
    unfold Int.ModEq
    rw [mo259626_res_val]
    exact (Int.emod_emod_of_dvd x dvd_rfl).symm
  · intro h
    apply Fin.ext
    have h2 : ((a:ℕ):ℤ) % (q:ℤ) = a := Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.2)
    have h3 := mo259626_res_val q hq x
    unfold Int.ModEq at h
    rw [h, h2] at h3
    exact_mod_cast h3

lemma mo259626_eval_congr {k : ℕ} (q : ℤ) (P : MvPolynomial (Fin k) ℤ) (u v : Fin k → ℤ)
    (h : ∀ j, u j ≡ v j [ZMOD q]) :
    MvPolynomial.eval u P ≡ MvPolynomial.eval v P [ZMOD q] := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p r hp hr => rw [map_add, map_add]; exact hp.add hr
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    exact hp.mul (h i)

lemma mo259626_core (k R q : ℕ) (hq : 0 < q)
    (good : (Fin k → ℤ) → Prop) [DecidablePred good]
    (pG : (Fin k → Fin q) → Prop) [DecidablePred pG]
    (hper : ∀ u, good u ↔ pG (fun i => mo259626_res q hq (u i))) :
    |(q:ℤ)^k * (((OMA.S_mo_259626.ball k R).filter good).card : ℤ)
        - ((Finset.univ.filter pG).card : ℤ) * ((OMA.S_mo_259626.ball k R).card : ℤ)| ≤
      (q:ℤ)^k * min ((Finset.univ.filter pG).card : ℤ) ((q:ℤ)^k - (Finset.univ.filter pG).card)
        * k * ((q:ℤ)-1) * (2*(R:ℤ)+1)^(k-1) := by
  classical
  have hcount : ∀ H : Finset (Fin k → Fin q),
      (((OMA.S_mo_259626.ball k R).filter
        (fun u => (fun i => mo259626_res q hq (u i)) ∈ H)).card : ℤ) =
        ∑ g ∈ H, (mo259626_N k R q g : ℤ) := by
    intro H
    unfold mo259626_N
    have hf : ∀ g : Fin k → Fin q, ((OMA.S_mo_259626.ball k R).filter
        (fun u => ∀ i, u i ≡ ((g i : ℕ) : ℤ) [ZMOD (q:ℤ)])) =
        (OMA.S_mo_259626.ball k R).filter (fun u => (fun i => mo259626_res q hq (u i)) = g) := by
      intro g
      apply Finset.filter_congr
      intro u _
      constructor
      · intro h; funext i; exact (mo259626_res_eq_iff q hq (u i) (g i)).2 (h i)
      · intro h i; exact (mo259626_res_eq_iff q hq (u i) (g i)).1 (congrFun h i)
    simp only [hf, Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_ite_eq]
  have hgood : (OMA.S_mo_259626.ball k R).filter good = (OMA.S_mo_259626.ball k R).filter
      (fun u => (fun i => mo259626_res q hq (u i)) ∈ Finset.univ.filter pG) := by
    apply Finset.filter_congr
    intro u _
    rw [hper u, Finset.mem_filter]
    simp
  have hTot : ((OMA.S_mo_259626.ball k R).card : ℤ) = ∑ g, (mo259626_N k R q g : ℤ) := by
    rw [← hcount Finset.univ]; simp
  have hcard : (Fintype.card (Fin k → Fin q) : ℤ) = (q:ℤ)^k := by simp
  have b1 := mo259626_key (fun g => (mo259626_N k R q g : ℤ)) _ (mo259626_D k R q hq)
    (Finset.univ.filter pG)
  have b2 := mo259626_key (fun g => (mo259626_N k R q g : ℤ)) _ (mo259626_D k R q hq)
    (Finset.univ.filter pG)ᶜ
  have hcs : ∑ g ∈ (Finset.univ.filter pG)ᶜ, (mo259626_N k R q g : ℤ) =
      ∑ g, (mo259626_N k R q g : ℤ) - ∑ g ∈ Finset.univ.filter pG, (mo259626_N k R q g : ℤ) := by
    rw [← Finset.sum_compl_add_sum (Finset.univ.filter pG)]; ring
  have hcc : (((Finset.univ.filter pG)ᶜ).card : ℤ) =
      (q:ℤ)^k - (Finset.univ.filter pG).card := by
    have h := Finset.card_add_card_compl (Finset.univ.filter pG)
    have h' : ((Finset.univ.filter pG).card : ℤ) + ((Finset.univ.filter pG)ᶜ).card =
        Fintype.card (Fin k → Fin q) := by exact_mod_cast h
    linarith
  rw [hgood, hcount, hTot]
  rw [hcard] at b1
  rw [hcard, hcs, hcc] at b2
  have e : (q:ℤ)^k * (∑ g, (mo259626_N k R q g : ℤ)
        - ∑ g ∈ Finset.univ.filter pG, (mo259626_N k R q g : ℤ))
      - ((q:ℤ)^k - (Finset.univ.filter pG).card) * ∑ g, (mo259626_N k R q g : ℤ) =
      -((q:ℤ)^k * ∑ g ∈ Finset.univ.filter pG, (mo259626_N k R q g : ℤ)
        - ((Finset.univ.filter pG).card : ℤ) * ∑ g, (mo259626_N k R q g : ℤ)) := by ring
  rw [e, abs_neg] at b2
  rcases le_total ((Finset.univ.filter pG).card : ℤ) ((q:ℤ)^k - (Finset.univ.filter pG).card)
    with h | h
  · rw [min_eq_left h]
    calc _ ≤ _ := b1
      _ = _ := by ring
  · rw [min_eq_right h]
    calc _ ≤ _ := b2
      _ = _ := by ring

theorem OMA.solution : OMA.R_mo_259626_R1.H1 := by
  unfold OMA.R_mo_259626_R1.H1 OMA.S_mo_259626.LocalBound
  intro k R q hk hq P S good ν T
  have hper : ∀ u : Fin k → ℤ, MvPolynomial.eval u P % (q:ℤ) =
      MvPolynomial.eval (fun j => ((mo259626_res q hq (u j) : ℕ) : ℤ)) P % (q:ℤ) := fun u =>
    mo259626_eval_congr q P _ _ (fun j => by
      rw [mo259626_res_val]; exact (Int.emod_emod_of_dvd _ dvd_rfl).symm)
  have hle : ν ≤ q ^ k := by
    have h : ν ≤ Fintype.card (Fin k → Fin q) := Finset.card_le_univ _
    simpa using h
  have hmin : ((min ν (q ^ k - ν) : ℕ) : ℤ) = min (ν : ℤ) ((q:ℤ) ^ k - ν) := by
    rw [Nat.cast_min, Nat.cast_sub hle, Nat.cast_pow]
  rw [hmin]
  refine @mo259626_core k R q hq _ _ _ _ ?_
  intro u
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by rw [← hper u]; exact h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by rw [hper u]; exact h⟩
