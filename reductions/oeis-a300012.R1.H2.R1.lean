import OMAReductions.R_oeis_a300012_R1

/-!
OEIS A300012, the finite inverse comparison. Credit: @Aranduil

Positive labels are used throughout, except for the final conversion back
to the shifted representation. Positions are zero based. For each k we
can compute the true unrestricted inverse minimum by checking a finite
set of simple paths: the horizon is (k-1)*(2*log₂ k+2)+1 vertices and the
permitted prime factors at i are the first k+i+1 primes. This is proved
without either hypothesis. Each comparison below only involves
these finite minima. One further position is to be brought into compliance
with the tighter limit of i+1 primes, with all k arrival times unchanged.

The difficult step can only occur during an excursion above the new
prime threshold, with noncoprime, nonadjacent endpoints below it. The
first twelve vertices of every minimizer for k at least seven are forced.
In particular comparison is unconditional through label forty.
-/
namespace OMA.R_oeis_a300012_R1_H2_R1

/-- Finite corrections with comparable endpoints. -/
def H1 : Prop :=
  let Adj (x y : ℕ) := ∃ p : ℕ, p.Prime ∧ (y = x*p ∨ x = y*p)
  let Path (L : List ℕ) := L.head? = some 1 ∧ L.Nodup ∧ L.IsChain Adj ∧ 0 ∉ L
  let Covers (L : List ℕ) (k : ℕ) := ∀ n : ℕ, 0 < n → n ≤ k → n ∈ L
  let Earlier (L M : List ℕ) (k : ℕ) := ∀ n : ℕ, 0 < n → n ≤ k → (∀ j, 0 < j → j < n → L.idxOf j = M.idxOf j) →
      L.idxOf n ≤ M.idxOf n
  let limit (k : ℕ) := (k-1)*(2*Nat.log 2 k+2)+1
  let Controlled (L : List ℕ) (m : ℕ) := ∀ i, ∀ h : i < L.length, i < m → ∀ p : ℕ, p.Prime → p ∣ L[i] → p ≤ Nat.nth Nat.Prime i
  let FiniteTest (L : List ℕ) (k : ℕ) := Path L ∧ Covers L k ∧ L.length ≤ limit k ∧
    ∀ i, ∀ h : i < L.length, ∀ p : ℕ, p.Prime → p ∣ L[i] → p ≤ Nat.nth Nat.Prime (k+i)
  let Minimal (L : List ℕ) (k : ℕ) := FiniteTest L k ∧ ∀ M, FiniteTest M k → Earlier L M k
  let Excursion (L : List ℕ) (i x y : ℕ) := let q := Nat.nth Nat.Prime i
    ∃ P A B S : List ℕ, ∃ z p : ℕ,
      L = P ++ (A ++ z :: (B ++ S)) ∧ P.length + A.length = i ∧
      P.getLast? = some x ∧ S.head? = some y ∧
      x < q ∧ y < q ∧ ¬Nat.Coprime x y ∧ ¬Adj x y ∧
      (∀ a ∈ A, q ≤ a) ∧ (∀ b ∈ B, q ≤ b) ∧ p.Prime ∧ q < p ∧ p ∣ z
  let Correctable (L : List ℕ) (k i : ℕ) := ∃ M, FiniteTest M k ∧ Controlled M (i+1) ∧
      ∀ t, 0 < t → t ≤ k → M.idxOf t = L.idxOf t
  ∀ k L i x y, 12 ≤ i → Nat.nth Nat.Prime i ≤ k → Minimal L k →
    Controlled L i → Excursion L i x y → (x ∣ y ∨ y ∣ x) → Correctable L k i

/-- Finite corrections with incomparable endpoints. -/
def H2 : Prop :=
  let Adj (x y : ℕ) := ∃ p : ℕ, p.Prime ∧ (y = x*p ∨ x = y*p)
  let Path (L : List ℕ) := L.head? = some 1 ∧ L.Nodup ∧ L.IsChain Adj ∧ 0 ∉ L
  let Covers (L : List ℕ) (k : ℕ) := ∀ n : ℕ, 0 < n → n ≤ k → n ∈ L
  let Earlier (L M : List ℕ) (k : ℕ) := ∀ n : ℕ, 0 < n → n ≤ k → (∀ j, 0 < j → j < n → L.idxOf j = M.idxOf j) →
      L.idxOf n ≤ M.idxOf n
  let limit (k : ℕ) := (k-1)*(2*Nat.log 2 k+2)+1
  let Controlled (L : List ℕ) (m : ℕ) := ∀ i, ∀ h : i < L.length, i < m → ∀ p : ℕ, p.Prime → p ∣ L[i] → p ≤ Nat.nth Nat.Prime i
  let FiniteTest (L : List ℕ) (k : ℕ) := Path L ∧ Covers L k ∧ L.length ≤ limit k ∧
    ∀ i, ∀ h : i < L.length, ∀ p : ℕ, p.Prime → p ∣ L[i] → p ≤ Nat.nth Nat.Prime (k+i)
  let Minimal (L : List ℕ) (k : ℕ) := FiniteTest L k ∧ ∀ M, FiniteTest M k → Earlier L M k
  let Excursion (L : List ℕ) (i x y : ℕ) := let q := Nat.nth Nat.Prime i
    ∃ P A B S : List ℕ, ∃ z p : ℕ,
      L = P ++ (A ++ z :: (B ++ S)) ∧ P.length + A.length = i ∧
      P.getLast? = some x ∧ S.head? = some y ∧
      x < q ∧ y < q ∧ ¬Nat.Coprime x y ∧ ¬Adj x y ∧
      (∀ a ∈ A, q ≤ a) ∧ (∀ b ∈ B, q ≤ b) ∧ p.Prime ∧ q < p ∧ p ∣ z
  let Correctable (L : List ℕ) (k i : ℕ) := ∃ M, FiniteTest M k ∧ Controlled M (i+1) ∧
      ∀ t, 0 < t → t ≤ k → M.idxOf t = L.idxOf t
  ∀ k L i x y, 12 ≤ i → Nat.nth Nat.Prime i ≤ k → Minimal L k →
    Controlled L i → Excursion L i x y → ¬ x ∣ y → ¬ y ∣ x → Correctable L k i

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_oeis_a300012_R1.H2 := by
  let Adj (x y : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ (y = x*p ∨ x = y*p)

  let Path (L : List ℕ) : Prop :=
    L.head? = some 1 ∧ L.Nodup ∧ L.IsChain Adj ∧ 0 ∉ L

  let Covers (L : List ℕ) (k : ℕ) : Prop := ∀ n : ℕ, 0 < n → n ≤ k → n ∈ L

  let Earlier (L M : List ℕ) (k : ℕ) : Prop :=
    ∀ n : ℕ, 0 < n → n ≤ k → (∀ j, 0 < j → j < n → L.idxOf j = M.idxOf j) →
      L.idxOf n ≤ M.idxOf n

  let Optimal (L : List ℕ) (k : ℕ) : Prop :=
    Path L ∧ Covers L k ∧ ∀ M, Path M → Covers M k → Earlier L M k

  let wt (x : ℕ) := x.primeFactorsList.length

  have wt_value (x : ℕ) : wt x = (x.primeFactorsList.length) := rfl

  have adj_rev {x y : ℕ} (h : Adj x y) : Adj y x := by
    obtain ⟨p,hp,h⟩ := h
    exact ⟨p,hp,h.symm⟩

  have adj_pos {x y : ℕ} (h : Adj x y) (hx : x ≠ 0) : y ≠ 0 := by
    obtain ⟨p,hp,h|h⟩ := h
    · rw [h];exact mul_ne_zero hx hp.ne_zero
    · intro hy;simp [hy] at h;contradiction

  have wt_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : wt (x*y) = wt x + wt y := by
    simpa only [wt,List.length_append] using (Nat.perm_primeFactorsList_mul hx hy).length_eq

  have factor_sum {f : ℕ → ℤ} {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) :
      ((x*p).primeFactorsList.map f).sum = (x.primeFactorsList.map f).sum + f p := by
    rw [((Nat.perm_primeFactorsList_mul hx hp.ne_zero).map f).sum_eq,
      Nat.primeFactorsList_prime hp,List.map_append,List.sum_append]
    simp

  have weight_step (f : ℕ → ℤ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) {x y : ℕ}
      (h : Adj x y) (hx : x ≠ 0) :
      (x.primeFactorsList.map f).sum ≤ (y.primeFactorsList.map f).sum + 1 := by
    have hy := adj_pos h hx
    obtain ⟨p,hp,h|h⟩ := h <;> have := hf p
    · rw [h,factor_sum hx hp];omega
    · rw [h,factor_sum hy hp];omega

  have weight_path (f : ℕ → ℤ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
      {x y : ℕ} (hx : x ≠ 0) (M : List ℕ) (h : (x :: (M ++ [y])).IsChain Adj) :
      (x.primeFactorsList.map f).sum ≤ (y.primeFactorsList.map f).sum + M.length + 1 := by
    induction M generalizing x with
    | nil => exact (by simpa using weight_step f hf (List.isChain_cons_cons.mp h).1 hx)
    | cons a M ih =>
      obtain ⟨e,h⟩ := List.isChain_cons_cons.mp h
      have := weight_step f hf e hx
      have := ih (adj_pos e hx) h
      rw [List.length_cons]
      omega

  have sum_eq_const {f : ℕ → ℤ} {l : List ℕ} {a : ℤ} (h : ∀ p ∈ l, f p = a) :
      (l.map f).sum = l.length * a := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨ha,h⟩ := List.forall_mem_cons.mp h
      rw [List.map_cons,List.sum_cons,ha,ih h,List.length_cons,Nat.cast_succ]
      ring

  /- Visiting z with a prime absent from both coprime endpoints costs at
  least two steps beyond the usual factor distance. -/
  have toll {x y z p : ℕ} (hx : x ≠ 0) (hz : z ≠ 0) (hc : Nat.Coprime x y)
      (hp : p.Prime) (hpz : p ∣ z) (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y)
      (A B : List ℕ) (ha : (x :: (A ++ [z])).IsChain Adj)
      (hb : (z :: (B ++ [y])).IsChain Adj) :
      wt x + wt y ≤ A.length+B.length := by
    let f : ℕ → ℤ := fun i => if i ∣ x then 1 else -1
    let g : ℕ → ℤ := fun i => if i ∣ x ∨ i = p then 1 else -1
    have u := weight_path f (fun i => by unfold f; split <;> decide) hx A ha
    have v := weight_path g (fun i => by unfold g; split <;> decide) hz B hb
    have l : (x.primeFactorsList.map f).sum = x.primeFactorsList.length * (1:ℤ) := by
      apply sum_eq_const
      intro i hi
      exact if_pos (Nat.dvd_of_mem_primeFactorsList hi)
    have r : (y.primeFactorsList.map g).sum = y.primeFactorsList.length * (-1:ℤ) := by
      apply sum_eq_const
      intro i hi
      have hy := Nat.dvd_of_mem_primeFactorsList hi
      have hprime := Nat.prime_of_mem_primeFactorsList hi
      have hnx : ¬ i ∣ x := fun hh => hprime.not_dvd_one
        (by rw [← hc.gcd_eq_one];exact Nat.dvd_gcd hh hy)
      exact if_neg (by rintro (hh|rfl); exact hnx hh; exact hpy hy)
    have hle (L : List ℕ) : (L.map f).sum ≤ (L.map g).sum := by
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
        apply add_le_add _ ih
        dsimp only [f,g]
        by_cases h : a ∣ x
        · rw [if_pos h, if_pos (Or.inl h)]
        · rw [if_neg h];split <;> omega
    obtain ⟨w,hw⟩ := hpz
    rw [Nat.mul_comm] at hw
    have hw0 : w ≠ 0 := by intro h;simp [h] at hw;contradiction
    rw [hw,factor_sum hw0 hp] at u v
    have hf : f p = -1 := if_neg hpx
    have hg : g p = 1 := if_pos (Or.inr rfl)
    have := hle w.primeFactorsList
    unfold wt
    omega


  have idx_map {f : ℕ → ℕ} (hf : Function.Injective f) (L : List ℕ) (x : ℕ) :
      (L.map f).idxOf (f x) = L.idxOf x := by
    induction L with
    | nil => simp
    | cons y L ih =>
      by_cases h : y = x
      · simp [h]
      · have h' : f y ≠ f x := hf.ne h
        simp [h,h',ih]

  let flip (p q x : ℕ) :=
    if x = 0 then 0 else (x.primeFactorsList.map (Equiv.swap p q)).prod

  have flip_value (p q x : ℕ) : flip p q x = (if x = 0 then 0 else (x.primeFactorsList.map (Equiv.swap p q)).prod) := rfl

  have swap_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ℕ} (hx : x.Prime) : (Equiv.swap p q x).Prime := by
    by_cases a : x = p
    · simp [a,hq]
    by_cases b : x = q
    · simp [b,hp]
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    exact hx

  have flip_prod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℕ) (hx : x ≠ 0) :
      List.Perm (x.primeFactorsList.map (Equiv.swap p q)) (flip p q x).primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · rw [flip_value,if_neg hx]
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      exact swap_prime hp hq (Nat.prime_of_mem_primeFactorsList hi)

  have flip_inv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℕ) : flip p q (flip p q x) = x := by
    by_cases hx : x = 0
    · simp [hx,flip]
    have h := ((flip_prod hp hq x hx).map (Equiv.swap p q)).prod_eq
    have he : x = ((flip p q x).primeFactorsList.map (Equiv.swap p q)).prod := by
      simpa [List.map_map,Function.comp_def,Nat.prod_primeFactorsList hx] using h
    have hn : flip p q x ≠ 0 := by
      intro hz
      rw [hz,Nat.primeFactorsList_zero,List.map_nil,List.prod_nil] at he
      simp [he,flip] at hz
    rw [flip_value,if_neg hn]
    exact he.symm

  have flip_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : Function.Injective (flip p q) :=
    Function.LeftInverse.injective (f := flip p q) (g := flip p q) (flip_inv hp hq)

  have flip_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ℕ} (hx : x ≠ 0) : flip p q x ≠ 0 := by
    have h := (flip_inj hp hq).ne hx
    simpa only [show flip p q 0 = 0 by simp [flip]] using h

  have flip_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ℕ} (hx : ¬ q ∣ x) : ¬ p ∣ flip p q x := by
    have hn : x ≠ 0 := fun h => hx (by simp [h])
    intro hd
    have h := (Nat.mem_primeFactorsList_iff_dvd (flip_ne hp hq hn) hp).mpr hd
    obtain ⟨i,hi,he⟩ := List.mem_map.mp ((flip_prod hp hq x hn).mem_iff.mpr h)
    have heq : i = q := (Equiv.swap p q).injective (by simpa using he)
    subst i
    exact hx (Nat.dvd_of_mem_primeFactorsList hi)

  have flip_adj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x y : ℕ} (h : Adj x y) : Adj (flip p q x) (flip p q y) := by
    have go (x r : ℕ) (hr : r.Prime) : flip p q (x*r) = flip p q x * Equiv.swap p q r := by
      by_cases hx : x = 0
      · simp [hx,flip]
      rw [flip_value,if_neg (mul_ne_zero hx hr.ne_zero),flip_value,if_neg hx,
        ((Nat.perm_primeFactorsList_mul hx hr.ne_zero).map (Equiv.swap p q)).prod_eq,
        Nat.primeFactorsList_prime hr,List.map_append,List.prod_append,List.map_singleton,
        List.prod_singleton]
    obtain ⟨r,hr,h⟩ := h
    refine ⟨_,swap_prime hp hq hr,?_⟩
    rcases h with rfl|rfl
    · exact Or.inl (go _ _ hr)
    · exact Or.inr (go _ _ hr)

  have flip_path {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {L : List ℕ} (h : Path L) : Path (L.map (flip p q)) := by
    refine ⟨by simp [List.head?_map,h.1,flip],h.2.1.map (flip_inj hp hq),?_,?_⟩
    · rw [List.isChain_map]
      exact h.2.2.1.imp (fun _ _ => flip_adj hp hq)
    · intro hh
      obtain ⟨x,hx,h0⟩ := List.mem_map.mp hh
      exact flip_ne hp hq (fun e => h.2.2.2 (e ▸ hx)) h0



  have flip_fix {p q x : ℕ} (hp : ¬ p ∣ x) (hq : ¬ q ∣ x) : flip p q x = x := by
    have hn : x ≠ 0 := fun h => hp (by simp [h])
    have he : x.primeFactorsList.map (Equiv.swap p q) = x.primeFactorsList.map id := by
      apply List.map_congr_left
      intro i hi
      have := Nat.dvd_of_mem_primeFactorsList hi
      exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction) (by rintro rfl;contradiction)
    rw [flip_value,if_neg hn,he,List.map_id,Nat.prod_primeFactorsList hn]

  have flip_small {p q x : ℕ} (hx : 0 < x) (h : x < p) (h' : x < q) : flip p q x = x :=
    flip_fix (fun hd => (Nat.le_of_dvd hx hd).not_gt h)
      (fun hd => (Nat.le_of_dvd hx hd).not_gt h')


  have down (x : ℕ) (hx : x ≠ 0) :
      ∃ U : List ℕ, (U ++ [1]).head? = some x ∧
        (U ++ [1]).IsChain Adj ∧ (U ++ [1]).Nodup ∧ U.length = wt x ∧
        ∀ a ∈ U, a ∣ x := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases he : x = 1
      · exact ⟨[],by simp [he],by simp,by simp,by simp [wt,he],by simp⟩
      let p := x.minFac
      have hp : p.Prime := Nat.minFac_prime he
      let y := x/p
      have hy : y*p = x := Nat.div_mul_cancel (Nat.minFac_dvd x)
      have hy0 : y ≠ 0 := by intro h; rw [h,zero_mul] at hy;exact hx hy.symm
      have hlt : y < x := Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨U,hu,hc,hn,hl,hd⟩ := ih y hlt hy0
      refine ⟨x :: U,rfl,?_,?_,?_,?_⟩
      · obtain ⟨V,hv⟩ := List.head?_eq_some_iff.mp hu
        rw [List.cons_append,hv,List.isChain_cons_cons]
        rw [hv] at hc
        exact ⟨⟨p,hp,Or.inr hy.symm⟩,hc⟩
      · rw [List.cons_append,List.nodup_cons]
        refine ⟨?_,hn⟩
        intro h
        rcases List.mem_append.mp h with h|h
        · exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) (hd _ h))
        exact he (List.mem_singleton.mp h)
      · have h := wt_mul hy0 hp.ne_zero
        rw [hy,show wt p = 1 by rw [wt_value,Nat.primeFactorsList_prime hp];rfl] at h
        rw [List.length_cons,hl,h]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact dvd_refl _
        exact dvd_trans (hd _ ha) ⟨p,hy.symm⟩

  have through_one {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : Nat.Coprime x y) :
      ∃ W : List ℕ, W.head? = some x ∧ W.getLast? = some y ∧
        W.IsChain Adj ∧ W.Nodup ∧ 0 ∉ W ∧ W.length = wt x + wt y + 1 ∧
        1 ∈ W ∧ W.idxOf 1 = wt x := by
    obtain ⟨U,hu,cu,nu,lu,du⟩ := down x hx
    obtain ⟨V,hv,cv,nv,lv,dv⟩ := down y hy
    have a : 1 ∉ U := fun h => (List.nodup_append.mp nu).2.2 _ h _ (by simp) rfl
    have b : 1 ∉ V := fun h => (List.nodup_append.mp nv).2.2 _ h _ (by simp) rfl
    have cr : (1 :: V.reverse).IsChain Adj := by
      have h : (V ++ [1]).reverse.IsChain Adj :=
        List.isChain_reverse.mpr (cv.imp (fun _ _ h => adj_rev h))
      simpa using h
    have hn : (U ++ (1 :: V.reverse)).Nodup := by
      refine List.nodup_append.mpr ⟨(List.nodup_append.mp nu).1,?_,?_⟩
      · exact List.nodup_cons.mpr ⟨by simpa using b,List.nodup_reverse.mpr (List.nodup_append.mp nv).1⟩
      · rintro z hz w h rfl
        rcases List.mem_cons.mp h with rfl|h
        · contradiction
        have hh := Nat.dvd_gcd (du _ hz) (dv _ (List.mem_reverse.mp h))
        rw [hc.gcd_eq_one] at hh
        exact a ((Nat.eq_one_of_dvd_one hh) ▸ hz)
    refine ⟨U ++ (1 :: V.reverse),?_,?_,?_,hn,?_,?_,by simp,?_⟩
    · rw [show U ++ (1 :: V.reverse) = (U ++ [1]) ++ V.reverse by simp]
      rw [List.head?_append,hu];rfl
    · have hh := congrArg List.getLast? (show (V ++ [1]).reverse = 1 :: V.reverse by simp)
      rw [List.getLast?_reverse,hv] at hh
      simp [List.getLast?_append,hh.symm]
    · have h := List.isChain_append.mp cu
      apply h.1.append cr
      simpa using h.2.2
    · simp only [List.mem_append,List.mem_cons,List.mem_reverse]
      rintro (h|h|h)
      · exact hx (zero_dvd_iff.mp (du _ h))
      · contradiction
      · exact hy (zero_dvd_iff.mp (dv _ h))
    · simp [lu,lv,Nat.add_assoc]
    · rw [List.idxOf_append_of_notMem a,lu]; simp

  have scale_chain {L : List ℕ} (h : L.IsChain Adj) (c : ℕ) :
      (L.map (c*·)).IsChain Adj := by
    rw [List.isChain_map]
    apply h.imp
    intro x y he
    obtain ⟨p,hp,h|h⟩ := he
    · exact ⟨p,hp,Or.inl (by simp [h,mul_assoc])⟩
    · exact ⟨p,hp,Or.inr (by simp [h,mul_assoc])⟩

  have scale_nonzero {L : List ℕ} {c : ℕ} (hc : c ≠ 0) (h : 0 ∉ L) :
      0 ∉ L.map (c*·) := by
    intro hh
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hh
    exact (mul_ne_zero hc (show z ≠ 0 by rintro rfl;contradiction)) he

  have route {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      ∃ W : List ℕ, W.head? = some x ∧ W.getLast? = some y ∧
        W.IsChain Adj ∧ W.Nodup ∧ 0 ∉ W ∧ W.length ≤ wt x + wt y + 1 := by
    let g := Nat.gcd x y
    have hg : 0 < g := Nat.gcd_pos_of_pos_left y (by omega)
    have h1 : g*(x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : g*(y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hx' : x/g ≠ 0 := by intro h;simp [h] at h1;exact hx h1.symm
    have hy' : y/g ≠ 0 := by intro h;simp [h] at h2;exact hy h2.symm
    obtain ⟨W,a,b,c,d,e,l,_⟩ := through_one hx' hy' (Nat.coprime_div_gcd_div_gcd hg)
    refine ⟨W.map (g*·),by simp [List.head?_map,a,h1],by simp [List.getLast?_map,b,h2],
      scale_chain c _,d.map (mul_right_injective₀ hg.ne'),scale_nonzero hg.ne' e,?_⟩
    have m := wt_mul hg.ne' hx'
    have n := wt_mul hg.ne' hy'
    rw [h1] at m
    rw [h2] at n
    rw [List.length_map];omega


  have last_some {L : List ℕ} (h : Path L) : ∃ x, L.getLast? = some x ∧ x ≠ 0 := by
    have hn : L ≠ [] := by intro hl;have := h.1;simp [hl] at this
    refine ⟨L.getLast hn,by simp [List.getLast?_eq_some_getLast hn],?_⟩
    intro hi
    exact h.2.2.2 (hi ▸ List.getLast_mem hn)

  have prime_avoid (L : List ℕ) (u : ℕ) :
      ∃ r : ℕ, r.Prime ∧ u < r ∧ ∀ x ∈ L, 0 < x → ¬ r ∣ x := by
    obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (max u L.sum+1)
    refine ⟨p,h,by omega,?_⟩
    intro x hx hx0 hd
    have h1 := Nat.le_of_dvd hx0 hd
    have h2 : x ≤ L.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
    omega

  have attach {P S W : List ℕ} {x y q : ℕ} (hp : Path P) (hl : P.getLast? = some x)
      (hs : S.head? = some y) (sc : S.IsChain Adj) (sn : S.Nodup) (sz : 0 ∉ S)
      (hd : ∀ a ∈ P, a ∉ S) (hq : q.Prime)
      (hf : ∀ a ∈ P ++ S, ¬ q ∣ a)
      (wa : W.head? = some x) (wb : W.getLast? = some y) (wc : W.IsChain Adj)
      (wn : W.Nodup) (wz : 0 ∉ W) :
      Path (P ++ (W.map (q*·) ++ S)) := by
    have he : (W.map (q*·)).head? = some (q*x) := by simp [List.head?_map,wa]
    have hv : (W.map (q*·)).getLast? = some (q*y) := by simp [List.getLast?_map,wb]
    have hw (a : ℕ) (ha : a ∈ W.map (q*·)) : q ∣ a := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha;exact dvd_mul_right _ _
    refine ⟨by rw [List.head?_append,hp.1];rfl,?_,?_,?_⟩
    · have hh : (W.map (q*·) ++ S).Nodup := by
        refine List.nodup_append.mpr ⟨wn.map (mul_right_injective₀ hq.ne_zero),sn,?_⟩
        rintro a ha b hb rfl
        exact hf _ (List.mem_append.mpr (Or.inr hb)) (hw _ ha)
      refine List.nodup_append.mpr ⟨hp.2.1,hh,?_⟩
      rintro a ha b hb rfl
      rcases List.mem_append.mp hb with hb|hb
      · exact hf _ (List.mem_append.mpr (Or.inl ha)) (hw _ hb)
      · exact hd _ ha hb
    · have hws : (W.map (q*·) ++ S).IsChain Adj := by
        apply (scale_chain wc q).append sc
        rw [hv,hs]
        simpa using
          (show Adj (q*y) y from ⟨q,hq,Or.inr (Nat.mul_comm _ _)⟩)
      apply hp.2.2.1.append hws
      rw [hl,List.head?_append,he]
      simpa using (show Adj x (q*x) from ⟨q,hq,Or.inl (Nat.mul_comm _ _)⟩)
    · have := hp.2.2.2
      have := scale_nonzero hq.ne_zero wz
      simp_all only [List.mem_append,not_false_eq_true,or_self]

  have extend_one {L : List ℕ} (h : Path L) (y : ℕ) (hy : y ≠ 0) :
      ∃ B, Path (L ++ B) ∧ y ∈ L ++ B := by
    by_cases he : y ∈ L
    · exact ⟨[],by simpa,by simpa⟩
    obtain ⟨x,hx,hx0⟩ := last_some h
    obtain ⟨r,hr,_,hf⟩ := prime_avoid (L ++ [y]) 0
    obtain ⟨W,a,b,c,d,e,_⟩ := route hx0 hy
    have hz : 0 ∉ L ++ [y] := by simp [h.2.2.2,Ne.symm hy]
    refine ⟨W.map (r*·) ++ [y],?_,by simp⟩
    apply attach h hx (by simp : [y].head? = some y) (by simp) (by simp)
      (by simp [Ne.symm hy]) (by intro a ha; simp; rintro rfl;contradiction) hr _ a b c d e
    intro z h
    exact hf z h (Nat.pos_of_ne_zero (by rintro rfl;contradiction))

  have extend_path {L : List ℕ} (h : Path L) (k : ℕ) :
      ∃ B, Path (L ++ B) ∧ Covers (L ++ B) k := by
    induction k with
    | zero => exact ⟨[],by simpa,fun n hn hu => by omega⟩
    | succ k ih =>
      obtain ⟨A,ha,hc⟩ := ih
      obtain ⟨B,hb,hm⟩ := extend_one ha (k+1) (by omega)
      refine ⟨A ++ B,by rwa [← List.append_assoc],?_⟩
      intro n hn hu
      rw [← List.append_assoc]
      by_cases h : n = k+1
      · rwa [h]
      · exact List.mem_append.mpr (Or.inl (hc n hn (by omega)))


  have optimal_compare {L N : List ℕ} {k q : ℕ} (h : Optimal L k) (hn : Path N)
      (hq : q ≤ k) (hu : 0 < q)
      (hc : ∀ i, 0 < i → i < q → i ∈ N ∧ N.idxOf i ≤ L.idxOf i) (hm : q ∈ N) :
      L.idxOf q ≤ N.idxOf q := by
    obtain ⟨B,hb,hk⟩ := extend_path hn k
    have he := h.2.2 _ hb hk
    have hprev : ∀ j, 0 < j → j < q → L.idxOf j = (N ++ B).idxOf j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj hlt
        obtain ⟨hjN,hjl⟩ := hc j hj hlt
        exact le_antisymm (he j hj (by omega) (fun i hi h => ih i h hi (by omega)))
          (by rwa [List.idxOf_append_of_mem hjN])
    have := he q hu hq hprev
    rwa [List.idxOf_append_of_mem hm] at this

  have prefix_path {A B : List ℕ} (h : Path (A ++ B)) (hn : A ≠ []) : Path A := by
    obtain ⟨u,T,rfl⟩ := List.exists_cons_of_ne_nil hn
    exact ⟨h.1,(List.nodup_append.mp h.2.1).1,(List.isChain_append.mp h.2.2.1).1,
      fun hz => h.2.2.2 (List.mem_append.mpr (Or.inl hz))⟩

  have splice_parts {P M S : List ℕ} (h : Path (P ++ (M ++ S))) (hn : P ≠ []) :
      Path P ∧ S.IsChain Adj ∧ S.Nodup ∧ 0 ∉ S ∧ ∀ a ∈ P, a ∉ S := by
    have h1 := List.nodup_append.mp h.2.1
    have h2 := List.isChain_append.mp h.2.2.1
    refine ⟨prefix_path h hn,(List.isChain_append.mp h2.2.1).2.1,
      (List.nodup_append.mp h1.2.1).2.1,?_,?_⟩
    · intro hs
      exact h.2.2.2 (by simp [hs])
    · intro a ha hs
      exact h1.2.2 a ha a (List.mem_append.mpr (Or.inr hs)) rfl

  have idx_during {x q : ℕ} {W : List ℕ} (hq : q.Prime)
      (hm : 1 ∈ W) (hw : W.idxOf 1 = wt x) :
      q ∈ W.map (q*·) ∧ (W.map (q*·)).idxOf q = wt x := by
    have he := idx_map (f := (q*·)) (mul_right_injective₀ hq.ne_zero) W 1
    rw [mul_one,hw] at he
    exact ⟨List.mem_map.mpr ⟨1,hm,mul_one _⟩,he⟩

  have hit_bound {A B T : List ℕ} {x z p q : ℕ} (hx : x ≠ 0) (hxq : x < q)
      (hz : z ≠ 0) (hp : p.Prime) (hq : q.Prime) (hpz : p ∣ z) (hpq : q < p)
      (h : Path ((A ++ [x]) ++ (B ++ z :: T)))
      (ha : q ∉ A ++ [x]) (hb : q ∉ B) (ht : q ∈ T) :
      (A ++ [x]).length + wt x < ((A ++ [x]) ++ (B ++ z :: T)).idxOf q := by
    have hpx : ¬ p ∣ x := fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd;omega
    have hpq' : ¬ p ∣ q := fun hd => hpq.not_ge (Nat.le_of_dvd hq.pos hd)
    have hc : Nat.Coprime x q := (hq.coprime_iff_not_dvd.mpr
      (fun hd => hxq.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd))).symm
    have hg := h.2.2.1
    rw [List.append_assoc,List.singleton_append] at hg
    have hg' := (List.isChain_append.mp hg).2.1
    have ha' : (x :: (B ++ [z])).IsChain Adj := by
      refine ((List.isChain_append (l₂ := T)).mp ?_).1
      simpa using hg'
    have hb' : (z :: T).IsChain Adj := (List.isChain_append.mp
      (List.isChain_cons.mp hg').2).2.1
    have he : T = T.take (T.idxOf q) ++ [q] ++ T.drop (T.idxOf q+1) := by
      have hu := List.idxOf_lt_length_of_mem ht
      have he := List.take_succ_eq_append_getElem hu
      rw [List.getElem_idxOf hu] at he
      rw [← he,List.take_append_drop]
    have hc' : (z :: (T.take (T.idxOf q) ++ [q])).IsChain Adj := by
      refine ((List.isChain_append (l₂ := T.drop (T.idxOf q+1))).mp ?_).1
      rw [List.cons_append,← he]
      exact hb'
    have hcost := toll hx hz hc hp hpz hpx hpq' B _ ha' hc'
    have hne : z ≠ q := by rintro rfl;contradiction
    rw [List.idxOf_append_of_notMem ha,List.idxOf_append_of_notMem hb]
    simp only [List.length_take] at hcost
    simp [hne]
    omega


  have attach_end {P W : List ℕ} {x q : ℕ} (hp : Path P) (hl : P.getLast? = some x)
      (hq : q.Prime) (hf : ∀ a ∈ P, ¬ q ∣ a)
      (wa : W.head? = some x) (wc : W.IsChain Adj) (wn : W.Nodup) (wz : 0 ∉ W) :
      Path (P ++ W.map (q*·)) := by
    refine ⟨by rw [List.head?_append,hp.1];rfl,?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨hp.2.1,wn.map (mul_right_injective₀ hq.ne_zero),?_⟩
      rintro a ha b hb rfl
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
      exact hf _ ha (dvd_mul_right _ _)
    · apply hp.2.2.1.append (scale_chain wc q)
      rw [hl,List.head?_map,wa]
      simpa using (show Adj x (q*x) from ⟨q,hq,Or.inl (Nat.mul_comm _ _)⟩)
    · exact fun h => (List.mem_append.mp h).elim hp.2.2.2 (scale_nonzero hq.ne_zero wz)

  have return_required {P M : List ℕ} {x q k : ℕ} (ho : Optimal (P ++ M) k)
      (hx : x ≠ 0) (hl : P.getLast? = some x) (hq : q.Prime) (hk : q ≤ k)
      (hf : ∀ a ∈ P, ¬ q ∣ a) (hm : ∀ a ∈ M, q ≤ a)
      (hcost : P.length + wt x < (P ++ M).idxOf q) : False := by
    have hn : P ≠ [] := by intro h;simp [h] at hl
    obtain ⟨W,a,_,c,d,e,_,i,j⟩ := through_one hx Nat.one_ne_zero (Nat.coprime_one_right x)
    have he := attach_end (prefix_path ho.1 hn) hl hq hf a c d e
    have hw := idx_during hq i j
    have hcmp : ∀ u, 0 < u → u < q → u ∈ P ++ W.map (q*·) ∧
        (P ++ W.map (q*·)).idxOf u ≤ (P ++ M).idxOf u := by
      intro u hu h
      have hu' : u ∈ P := (List.mem_append.mp (ho.2.1 u hu (by omega))).resolve_right
        (fun hh => h.not_ge (hm _ hh))
      exact ⟨List.mem_append.mpr (Or.inl hu'),by rw [List.idxOf_append_of_mem hu',
        List.idxOf_append_of_mem hu']⟩
    have hc := optimal_compare ho he hk hq.pos hcmp (List.mem_append.mpr <| Or.inr hw.1)
    have hnp : q ∉ P := fun h => hf q h (dvd_refl q)
    rw [List.idxOf_append_of_notMem (l₂ := W.map (q*·)) hnp, hw.2] at hc
    omega

  have rename_index {q r j : ℕ} (hq : q.Prime) (hr : r.Prime) (hj : 0 < j) (hu : j < q)
      (hv : q < r) (S : List ℕ) :
      (S.map (flip q r)).idxOf j = S.idxOf j := by
    have h := idx_map (flip_inj hq hr) S j
    rwa [flip_small hj hu (hu.trans hv)] at h

  have replace_middle {P M S W : List ℕ} {x y q k : ℕ}
      (ho : Optimal (P ++ (M ++ S)) k)
      (hx : x ≠ 0) (hxq : x < q) (hl : P.getLast? = some x) (hy : S.head? = some y)
      (hy0 : y ≠ 0) (hyq : y < q) (hq : q.Prime) (hk : q ≤ k)
      (hm : ∀ a ∈ M, q ≤ a)
      (hcost : P.length + wt x < (P ++ (M ++ S)).idxOf q)
      (wa : W.head? = some x) (wb : W.getLast? = some y) (wc : W.IsChain Adj)
      (wn : W.Nodup) (wz : 0 ∉ W) (wi : 1 ∈ W) (wj : W.idxOf 1 = wt x)
      (wlen : W.length ≤ M.length) : False := by
    obtain ⟨r,hr,hrq,hfree⟩ := prime_avoid (P ++ (M ++ S)) q
    let f := flip q r
    have hpath : Path (P.map f ++ (M.map f ++ S.map f)) := by
      simpa only [List.map_append] using flip_path hq hr ho.1
    have hne : P.map f ≠ [] := by simp;intro h;simp [h] at hl
    obtain ⟨hP,hS,hN,hZ,hD⟩ := splice_parts hpath hne
    have hu : ∀ a ∈ P.map f ++ S.map f, ¬ q ∣ a := by
      intro a ha
      rw [← List.map_append] at ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hi' : i ∈ P ++ (M ++ S) := by
        rcases List.mem_append.mp hi with h|h <;> simp [h]
      have hn : i ≠ 0 := by rintro rfl;exact ho.1.2.2.2 hi'
      exact flip_free hq hr (hfree i hi' (Nat.pos_of_ne_zero hn))
    have hl' : (P.map f).getLast? = some x := by
      have hxp : x ∈ P := by obtain ⟨U,h⟩ := List.getLast?_eq_some_iff.mp hl;simp [h]
      have hnxq : ¬ q ∣ x := by
        intro hd
        have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd
        omega
      simp [List.getLast?_map,hl,f,flip_fix hnxq (hfree _ (by simp [hxp]) (Nat.pos_of_ne_zero hx))]
    have hy' : (S.map f).head? = some y := by
      simp [List.head?_map,hy,f,flip_small (Nat.pos_of_ne_zero hy0) hyq (hyq.trans hrq)]
    let Q := W.map (q*·)
    have hnew := attach hP hl' hy' hS hN hZ hD hq hu wa wb wc wn wz
    have hcmp : ∀ j, 0 < j → j < q → j ∈ P.map f ++ (Q ++ S.map f) ∧
        (P.map f ++ (Q ++ S.map f)).idxOf j ≤ (P ++ (M ++ S)).idxOf j := by
      intro j hj hjq
      have hfix : f j = j := flip_small hj hjq (hjq.trans hrq)
      have hT (U : List ℕ) : j ∈ U.map f ↔ j ∈ U := by
        have h := List.mem_map_of_injective (flip_inj hq hr) (a := j) (l := U)
        rwa [show flip q r j = j from hfix] at h
      have he : j ∈ P ∨ j ∈ S := by
        have hh := ho.2.1 j hj (by omega)
        have hn : j ∉ M := fun h => hjq.not_ge (hm _ h)
        simpa [hn] using hh
      refine ⟨by simp only [List.mem_append,hT];tauto,?_⟩
      by_cases h : j ∈ P
      · rw [List.idxOf_append_of_mem ((hT P).mpr h),List.idxOf_append_of_mem h]
        exact le_of_eq (rename_index hq hr hj hjq hrq _)
      · have hq' : j ∉ Q := by
          intro h
          obtain ⟨i,_,hi⟩ := List.mem_map.mp h
          exact hjq.not_ge (Nat.le_of_dvd hj ⟨i,hi.symm⟩)
        rw [List.idxOf_append_of_notMem (mt (hT P).mp h),List.idxOf_append_of_notMem h,
          List.idxOf_append_of_notMem hq',List.idxOf_append_of_notMem
            (show j ∉ M from fun h => hjq.not_ge (hm _ h)),List.length_map]
        have hlen : Q.length ≤ M.length := by simpa [Q] using wlen
        unfold f
        rw [rename_index hq hr hj hjq hrq S]
        omega
    have hw := idx_during hq wi wj
    have he := optimal_compare ho hnew hk hq.pos hcmp
      (List.mem_append.mpr <| Or.inr <| List.mem_append.mpr <| Or.inl hw.1)
    have hnp : q ∉ P.map f := fun h => hu _ (List.mem_append.mpr <| Or.inl h) (dvd_refl _)
    rw [List.idxOf_append_of_notMem hnp,List.idxOf_append_of_mem hw.1,hw.2,List.length_map] at he
    omega


  have split_high (L : List ℕ) (q : ℕ) :
      ∃ B S : List ℕ, L = B ++ S ∧ (∀ b ∈ B, q ≤ b) ∧
        (S = [] ∨ ∃ y < q, S.head? = some y) := by
    induction L with
    | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
    | cons a L ih =>
      by_cases h : a < q
      · exact ⟨[],a::L,rfl,by simp,Or.inr ⟨a,h,rfl⟩⟩
      obtain ⟨B,S,rfl,hb,hs⟩ := ih
      exact ⟨a::B,S,rfl,List.forall_mem_cons.mpr ⟨by omega,hb⟩,hs⟩

  have split_left {L : List ℕ} (h : L.head? = some 1) {q : ℕ} (hq : q.Prime) :
      ∃ P A : List ℕ, ∃ x < q, L = P ++ A ∧ P.getLast? = some x ∧ ∀ a ∈ A, q ≤ a := by
    obtain ⟨B,S,he,hb,hs⟩ := split_high L.reverse q
    rcases hs with rfl|⟨x,hx,hs⟩
    · have hh : 1 ∈ L := by obtain ⟨T,ht⟩ := List.head?_eq_some_iff.mp h;simp [ht]
      have hm : 1 ∈ B := by simpa [he] using List.mem_reverse.mpr hh
      exact False.elim (hq.one_lt.not_ge (hb _ hm))
    exact ⟨S.reverse,B.reverse,x,hx,by simpa using congrArg List.reverse he,
      by simpa using hs,fun a ha => hb a (List.mem_reverse.mp ha)⟩

  /- If all large primes are absent up to the entry, and the next
  vertex has a prime above q, the run at height at least q is forced
  to return and the two small endpoint labels have a common factor. -/
  have common_factor {k q p z : ℕ} {U T : List ℕ}
      (ho : Optimal (U ++ z :: T) k) (hu : U.head? = some 1)
      (hq : q.Prime) (hk : q ≤ k) (hp : p.Prime) (hpq : q < p)
      (hz : p ∣ z) (hf : ∀ a ∈ U, ¬ q ∣ a) :
      ∃ P A B S : List ℕ, ∃ x y : ℕ,
        U = P ++ A ∧ T = B ++ S ∧ P.getLast? = some x ∧ S.head? = some y ∧
        x < q ∧ y < q ∧ (∀ a ∈ A, q ≤ a) ∧ (∀ b ∈ B, q ≤ b) ∧ ¬ Nat.Coprime x y := by
    have hn := ho.1.2.2.2
    have hz0 : z ≠ 0 := by rintro rfl;exact hn (by simp)
    have hzq := Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) hz
    have ht : q ∈ T := by
      have hh := ho.2.1 q hq.pos hk
      have huq : q ∉ U := fun h => hf q h (dvd_refl q)
      simpa [huq,show q ≠ z by omega] using hh
    obtain ⟨P,A,x,hxq,rfl,hx,ha⟩ := split_left hu hq
    have hx0 : x ≠ 0 := by
      obtain ⟨V,hv⟩ := List.getLast?_eq_some_iff.mp hx
      rintro rfl
      exact hn (by simp [hv])
    have hc : P.length + wt x < (P ++ (A ++ z :: T)).idxOf q := by
      obtain ⟨V,rfl⟩ := List.getLast?_eq_some_iff.mp hx
      refine hit_bound hx0 hxq hz0 hp hq hz hpq ?_ ?_ ?_ ht
      · rw [← List.append_assoc];exact ho.1
      · exact fun h => hf _ (List.mem_append.mpr (Or.inl h)) (dvd_refl _)
      · exact fun h => hf _ (List.mem_append.mpr (Or.inr h)) (dvd_refl _)
    obtain ⟨B,S,rfl,hb,hs⟩ := split_high T q
    have hm : ∀ u ∈ A ++ z :: B, q ≤ u := by
      intro u h
      rcases List.mem_append.mp h with h|h
      · exact ha u h
      rcases List.mem_cons.mp h with h|h
      · omega
      exact hb u h
    have ho' : Optimal (P ++ ((A ++ z :: B) ++ S)) k := by simpa using ho
    have hc' : P.length + wt x < (P ++ ((A ++ z :: B) ++ S)).idxOf q := by simpa using hc
    rcases hs with rfl|⟨y,hyq,hy⟩
    · have hfree : ∀ a ∈ P, ¬q ∣ a := fun a h => hf _ (List.mem_append.mpr (Or.inl h))
      rw [List.append_nil] at ho' hc'
      exact False.elim (return_required ho' hx0 hx hq hk hfree hm hc')
    refine ⟨P,A,B,S,x,y,rfl,rfl,hx,hy,hxq,hyq,ha,hb,?_⟩
    intro hcop
    have hy0 : y ≠ 0 := by
      obtain ⟨V,hv⟩ := List.head?_eq_some_iff.mp hy
      rintro rfl
      exact hn (by simp [hv])
    have hcxy : (x :: ((A ++ z :: B) ++ [y])).IsChain Adj := by
      obtain ⟨V,hv⟩ := List.getLast?_eq_some_iff.mp hx
      obtain ⟨W,hw⟩ := List.head?_eq_some_iff.mp hy
      have hall := ho'.1.2.2.1
      rw [hv,hw,List.append_assoc,List.singleton_append] at hall
      refine ((List.isChain_append (l₂ := W)).mp ?_).1
      simpa using (List.isChain_append.mp hall).2.1
    have hleft : (x :: (A ++ [z])).IsChain Adj := by
      refine ((List.isChain_append (l₂ := B ++ [y])).mp ?_).1
      simpa using hcxy
    have hright : (z :: (B ++ [y])).IsChain Adj := by
      have h := (List.isChain_cons.mp hcxy).2
      rw [List.append_assoc,List.cons_append] at h
      exact (List.isChain_append.mp h).2.1
    have hcost := toll hx0 hz0 hcop hp hz
      (fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) h;omega)
      (fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) h;omega) A B hleft hright
    obtain ⟨W,a,b,c,d,e,l,i,j⟩ := through_one hx0 hy0 hcop
    apply replace_middle ho' hx0 hxq hx hy hy0 hyq hq hk hm hc' a b c d e i j
    rw [List.length_append,List.length_cons]
    omega


  have wt_bound (x : ℕ) (hx : x ≠ 0) : wt x ≤ Nat.log 2 x := by
    apply Nat.le_log_of_pow_le (by decide)
    have he : ∀ L : List ℕ, (∀ p ∈ L, Nat.Prime p) → 2^L.length ≤ L.prod := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        intro h
        obtain ⟨ha,h⟩ := List.forall_mem_cons.mp h
        rw [List.length_cons,List.prod_cons,pow_succ',Nat.mul_comm a]
        rw [Nat.mul_comm L.prod]
        exact Nat.mul_le_mul ha.two_le (ih h)
    simpa only [wt,Nat.prod_primeFactorsList hx] using he x.primeFactorsList
      (fun _ h => Nat.prime_of_mem_primeFactorsList h)

  have prefix_at {L : List ℕ} {x : ℕ} (h : x ∈ L) :
      ∃ P S : List ℕ, L = P ++ S ∧ P.getLast? = some x ∧ P.length = L.idxOf x + 1 := by
    have he := List.idxOf_lt_length_of_mem h
    refine ⟨L.take (L.idxOf x+1),L.drop (L.idxOf x+1),(List.take_append_drop _ _).symm,?_,?_⟩
    · rw [List.take_succ_eq_append_getElem he,List.getElem_idxOf he]
      simp
    · rw [List.length_take,min_eq_left he]

  have next_bound {L : List ℕ} {k t x : ℕ} (ho : Optimal L k)
      (ht : t ≤ k) (hx : x ∈ L) (hx0 : 0 < x)
      (hh : ∀ j, 0 < j → j < t → L.idxOf j ≤ L.idxOf x) :
      L.idxOf t ≤ L.idxOf x + wt x + wt t + 2 ∨ t = 0 := by
    by_cases ht0 : t = 0
    · exact Or.inr ht0
    left
    obtain ⟨P,S,rfl,hp,hl⟩ := prefix_at hx
    have hpn : P ≠ [] := by intro he;simp [he] at hp
    have hP := prefix_path ho.1 hpn
    by_cases hm : t ∈ P
    · have hi := List.idxOf_lt_length_of_mem hm
      rw [List.idxOf_append_of_mem hm]
      omega
    obtain ⟨W,a,b,c,d,e,l⟩ := route hx0.ne' ht0
    obtain ⟨q,hq,_,hf⟩ := prime_avoid (P ++ [t]) 0
    have hz : 0 ∉ P ++ [t] := by simp [hP.2.2.2,Ne.symm ht0]
    have hr : Path (P ++ (W.map (q*·) ++ [t])) := by
      refine attach hP hp (by simp : [t].head? = some t) (by simp) (by simp)
        (by simp [Ne.symm ht0]) (by intro i hi;simp;rintro rfl;contradiction) hq ?_ a b c d e
      intro i hi
      exact hf i hi (Nat.pos_of_ne_zero (fun he => hz (he ▸ hi)))
    have ht' : t ∈ P ++ (W.map (q*·) ++ [t]) := by simp
    have hn := optimal_compare ho hr ht (Nat.pos_of_ne_zero ht0) (by
      intro j hj hjt
      have hu := hh j hj hjt
      have hjp : j ∈ P := by
        by_contra h
        rw [List.idxOf_append_of_notMem h] at hu
        omega
      exact ⟨List.mem_append.mpr (Or.inl hjp),by rw [List.idxOf_append_of_mem hjp,
        List.idxOf_append_of_mem hjp]⟩) ht'
    have hu := List.idxOf_lt_length_of_mem ht'
    simp only [List.length_append,List.length_map,List.length_singleton] at hu
    omega

  have maximum_prior (L : List ℕ) {n : ℕ} (hn : 0 < n) :
      ∃ x : ℕ, 0 < x ∧ x ≤ n ∧ ∀ j, 0 < j → j ≤ n → L.idxOf j ≤ L.idxOf x := by
    obtain ⟨x,hx,hg⟩ := Finset.exists_max_image (Finset.Icc 1 n) (fun j => L.idxOf j)
      ⟨n,Finset.mem_Icc.mpr ⟨hn,le_rfl⟩⟩
    exact ⟨x,(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,
      fun j hj hu => hg j (Finset.mem_Icc.mpr ⟨hj,hu⟩)⟩

  /- All prioritized visits occur before an explicit finite horizon. -/
  have horizon {L : List ℕ} {k : ℕ} (ho : Optimal L k) :
      ∀ t, 0 < t → t ≤ k → L.idxOf t ≤ (t-1)*(2*Nat.log 2 k+2) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hpos ht
      by_cases he : t = 1
      · obtain ⟨U,hu⟩ := List.head?_eq_some_iff.mp ho.1.1
        simp [hu,he]
      obtain ⟨x,hx,hxt,hm⟩ := maximum_prior L (by omega : 0 < t-1)
      have h := (next_bound ho ht (ho.2.1 x hx (by omega)) hx
        (fun j hj h => hm j hj (by omega))).resolve_right (by omega)
      have h1 := (wt_bound x hx.ne').trans (Nat.log_mono_right (b := 2) (show x ≤ k by omega))
      have h2 := (wt_bound t hpos.ne').trans (Nat.log_mono_right (b := 2) ht)
      have hi := (ih x (by omega) hx (by omega)).trans
        (Nat.mul_le_mul_right _ (show x-1 ≤ t-2 by omega))
      rw [show t-1=t-2+1 by omega,Nat.succ_mul]
      omega


  have lex_choice (C : List ℕ → Prop) (h : ∃ L, C L) (f : List ℕ → ℕ → ℕ) (n : ℕ) :
      ∃ L, C L ∧ ∀ M, C M → ∀ i < n, (∀ j < i, f L j = f M j) → f L i ≤ f M i := by
    classical
    induction n with
    | zero =>
      obtain ⟨L,hL⟩ := h
      exact ⟨L,hL,by simp⟩
    | succ n ih =>
      obtain ⟨X,hx,hmin⟩ := ih
      let P := fun t => ∃ L, C L ∧ (∀ j < n, f X j = f L j) ∧ f L n = t
      have hex : ∃ t, P t := ⟨f X n,X,hx,fun _ _ => rfl,rfl⟩
      obtain ⟨L,hL,hprev,ht⟩ := Nat.find_spec hex
      refine ⟨L,hL,?_⟩
      intro M hM i hi hp
      by_cases hn : i = n
      · subst i
        rw [ht]
        exact Nat.find_min' hex ⟨M,hM,fun j hj => (hprev j hj).trans (hp j hj),rfl⟩
      · have hlt : i < n := by omega
        rw [← hprev i hlt]
        exact hmin M hM i hlt (fun j hj => (hprev j (by omega)).trans (hp j hj))

  let limit (k : ℕ) := (k-1)*(2*Nat.log 2 k+2)+1

  have limit_value (k : ℕ) : limit k = ((k-1)*(2*Nat.log 2 k+2)+1) := rfl

  have short_opt (k : ℕ) :
      ∃ L, Optimal L k ∧ L.length ≤ limit k := by
    obtain ⟨A,ha,hk⟩ := extend_path (show Path [1] by simp [Path]) k
    obtain ⟨L,⟨hl,hc⟩,he⟩ := lex_choice (fun L => Path L ∧ Covers L k)
      ⟨_,ha,hk⟩ (fun L i => L.idxOf (i+1)) k
    have ho : Optimal L k := by
      refine ⟨hl,hc,?_⟩
      intro M hp hm i hi hu hs
      cases i with
      | zero => omega
      | succ i =>
        exact he M ⟨hp,hm⟩ i hu (fun j hj => hs _ (by omega) (by omega))
    let P := L.take (limit k)
    have hn : P ≠ [] := by
      obtain ⟨T,ht⟩ := List.head?_eq_some_iff.mp hl.1
      simp [P,ht,limit]
    have hP : Path P := prefix_path (B := L.drop (limit k))
      (by simpa [P] using hl) hn
    have hi : ∀ j, 0 < j → j ≤ k → j ∈ P := by
      intro j hj hu
      have h := (horizon ho j hj hu).trans
        (Nat.mul_le_mul_right (2*Nat.log 2 k+2) (Nat.sub_le_sub_right hu 1))
      have ht := List.idxOf_lt_length_of_mem (hc _ hj hu)
      apply ((L.take_prefix (limit k)).mem_iff_idxOf_lt_length j).mpr
      rw [List.length_take,limit_value]
      omega
    have hs (j : ℕ) (hj : 0 < j) (hu : j ≤ k) : P.idxOf j = L.idxOf j :=
      (L.take_prefix _).idxOf_eq_of_mem (hi j hj hu)
    refine ⟨P,⟨hP,hi,?_⟩,by simp [P]⟩
    intro M hm hm' j hj hu he'
    rw [hs _ hj hu]
    exact ho.2.2 _ hm hm' _ hj hu (fun i a b => (hs _ a (by omega)).symm.trans (he' _ a b))

  let Controlled (L : List ℕ) (m : ℕ) : Prop :=
    ∀ i, ∀ h : i < L.length, i < m → ∀ p : ℕ, p.Prime → p ∣ L[i] → p ≤ Nat.nth Nat.Prime i

  let FiniteTest (L : List ℕ) (k : ℕ) : Prop :=
    Path L ∧ Covers L k ∧ L.length ≤ limit k ∧
    ∀ i, ∀ h : i < L.length, ∀ p : ℕ, p.Prime → p ∣ L[i] → p ≤ Nat.nth Nat.Prime (k+i)

  let Preferred (L : List ℕ) (k m : ℕ) : Prop :=
    Optimal L k ∧ L.length ≤ limit k ∧ Controlled L m ∧
      ∀ M, Optimal M k ∧ M.length ≤ limit k ∧ Controlled M m →
        ∀ i < limit k, (∀ j < i, L.getD j 0 = M.getD j 0) → L.getD i 0 ≤ M.getD i 0

  have prefer {L : List ℕ} {k m : ℕ} (h : Optimal L k) (hl : L.length ≤ limit k)
      (hc : Controlled L m) : ∃ M, Preferred M k m := by
    obtain ⟨M,⟨a,b,c⟩,d⟩ := lex_choice
      (fun N => Optimal N k ∧ N.length ≤ limit k ∧ Controlled N m)
      ⟨_,h,hl,hc⟩ (fun N j => N.getD j 0) (limit k)
    exact ⟨M,a,b,c,d⟩

  have eq_optimal {L M : List ℕ} {k : ℕ} (h : Optimal L k) (hm : Path M) (hc : Covers M k)
      (he : ∀ j, 0 < j → j ≤ k → M.idxOf j = L.idxOf j) : Optimal M k := by
    refine ⟨hm,hc,?_⟩
    intro N hn hu j hj ht hs
    rw [he _ hj ht]
    exact h.2.2 N hn hu j hj ht (fun i a b => (he i a (by omega)).symm.trans (hs _ a b))

  have min_transfer {L M : List ℕ} {k : ℕ} (h : Optimal L k) (hm : Path M) (hc : Covers M k)
      (he : Earlier M L k) : Optimal M k := by
    apply eq_optimal h hm hc
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj hu
      exact le_antisymm (he j hj hu (fun i a b => ih i b a (by omega)))
        (h.2.2 M hm hc j hj hu (fun i a b => (ih i b a (by omega)).symm))


  have nth_hi (i : ℕ) : i < Nat.nth Nat.Prime i := by
    induction i with
    | zero => rw [Nat.nth_prime_zero_eq_two];decide
    | succ i ih =>
      have h : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
      omega

  have fresh_product {L : List ℕ} (h : Path L) {i : ℕ} (hi : i < L.length)
      {p : ℕ} (hp : p.Prime) (hd : p ∣ L[i]) (hf : ∀ j, ∀ hj : j < L.length, j < i → ¬ p ∣ L[j]) :
      ∃ j, ∃ hj : j < L.length, j < i ∧ L[i] = L[j] * p := by
    cases i with
    | zero =>
      have hh := h.1
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hh
      rw [Option.some.inj hh] at hd
      exact False.elim (hp.not_dvd_one hd)
    | succ i =>
      have hi' : i < L.length := by omega
      have hu := hf i hi' (by omega)
      obtain ⟨r,hr,he|he⟩ := List.isChain_iff_getElem.mp h.2.2.1 i hi
      · rw [he] at hd
        have hh := (hp.dvd_mul.mp hd).resolve_left hu
        have : p = r := (hr.dvd_iff_eq hp.ne_one).mp hh |>.symm
        exact ⟨i,hi',by omega,by rw [this,he]⟩
      · exact False.elim (hu (he.symm ▸ dvd_mul_of_dvd_left hd r))

  have no_large {L : List ℕ} {k m i p q : ℕ} (h : Preferred L k m)
      (hi : i < L.length) (hmi : m ≤ i)
      (hq : q.Prime) (hk : k < q) (hp : p.Prime) (hd : p ∣ L[i])
      (hf : ∀ j, ∀ hj : j < L.length, j < i → ∀ r : ℕ, r.Prime → r ∣ L[j] → r < q) :
      p ≤ q := by
    by_contra! hbad
    let f := flip q p
    have ha (j : ℕ) (hj : j < L.length) (hu : j < i) : f L[j] = L[j] := by
      exact flip_fix (fun h => (Nat.lt_irrefl _ (hf j hj hu q hq h)))
        (fun h => hbad.not_ge (hf j hj hu p hp h).le)
    obtain ⟨j,hj,hji,he⟩ := fresh_product h.1.1 hi hp hd
      (fun j hj hu hd => hbad.not_ge (hf j hj hu p hp hd).le)
    have hz : L[j] ≠ 0 := by
      intro hh
      exact h.1.1.2.2.2 (hh ▸ List.getElem_mem hj)
    have hlt : f L[i] < L[i] := by
      have hmul : f (L[j]*p) = f L[j]*q := by
        unfold f
        rw [flip_value,if_neg (mul_ne_zero hz hp.ne_zero),flip_value,if_neg hz,
          ((Nat.perm_primeFactorsList_mul hz hp.ne_zero).map (Equiv.swap q p)).prod_eq,
          Nat.primeFactorsList_prime hp,List.map_append,List.prod_append,List.map_singleton,
          List.prod_singleton,Equiv.swap_apply_right]
      rw [he,hmul,ha j hj hji]
      exact Nat.mul_lt_mul_of_pos_left hbad (Nat.pos_of_ne_zero hz)
    have hmem : Covers (L.map f) k := by
      intro t ht ht'
      exact List.mem_map.mpr ⟨t,h.1.2.1 t ht ht',flip_small ht (by omega) (by omega)⟩
    have ho : Optimal (L.map f) k := eq_optimal h.1 (flip_path hq hp h.1.1) hmem
      (fun t ht ht' => rename_index hq hp ht (by omega) hbad L)
    have hc : Controlled (L.map f) m := by
      intro j hj hlt'
      have h' : j < L.length := by simpa using hj
      rw [List.getElem_map,ha j h' (by omega)]
      exact h.2.2.1 j h' hlt'
    have hu := h.2.2.2 _ ⟨ho,by simpa using h.2.1,hc⟩ i (lt_of_lt_of_le hi h.2.1) (by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by simp;omega),
        List.getElem_map,ha _ _ hj])
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map] at hu
    exact hlt.not_ge hu

  /- An independent finite bound on the alphabet of the unrestricted
  minimizer. At position i it suffices to admit the first k+i+1 primes. -/
  have finite_test {L : List ℕ} {k m : ℕ} (h : Preferred L k m) : FiniteTest L k := by
    refine ⟨h.1.1,h.1.2.1,h.2.1,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi p hp hd
      by_cases hm : i < m
      · exact (h.2.2.1 i hi hm p hp hd).trans
          (Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega))
      exact no_large h hi (by omega) (Nat.prime_nth_prime _)
        (lt_of_le_of_lt (by omega : k ≤ k+i) (nth_hi _)) hp hd (fun j hj hj' r hr hdr =>
          lt_of_le_of_lt (ih j hj' hj r hr hdr)
            (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)))


  have vertex_bound {L : List ℕ} {k : ℕ} (h : FiniteTest L k) :
      ∀ i, ∀ h : i < L.length, L[i] ≤ (Nat.nth Nat.Prime (k+limit k))^i := by
    let R := Nat.nth Nat.Prime (k+limit k)
    have hr : 1 ≤ R := (Nat.prime_nth_prime _).one_lt.le
    intro i
    induction i with
    | zero =>
      intro h0
      have hh := h.1.1
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem h0] at hh
      rw [Option.some.inj hh,pow_zero]
    | succ i ih =>
      intro hi
      have hi' : i < L.length := by omega
      change L[i+1] ≤ R^(i+1)
      rw [pow_succ]
      apply le_trans _ (Nat.mul_le_mul_right R (ih hi'))
      obtain ⟨p,hp,hp'|hp'⟩ := List.isChain_iff_getElem.mp h.1.2.2.1 i hi
      · have hle : p ≤ R := (h.2.2.2 _ hi p hp (by rw [hp'];exact dvd_mul_left _ _)).trans
          (Nat.nth_monotone Nat.infinite_setOfPred_prime
            (Nat.add_le_add_left (le_trans hi.le h.2.2.1) k))
        rw [hp']
        exact Nat.mul_le_mul_left _ hle
      · have hu : L[i+1] ≤ L[i] := by
          rw [hp']
          exact Nat.le_mul_of_pos_right _ hp.pos
        exact hu.trans (Nat.le_mul_of_pos_right _ hr)

  /- An optimal segment above q also cannot have adjacent endpoints.
  Dropping the excursion would move the smaller-priority endpoint earlier. -/
  have not_adjacent {P M S : List ℕ} {k x y q : ℕ} (ho : Optimal (P ++ (M ++ S)) k)
      (hx : P.getLast? = some x) (hy : S.head? = some y) (hyq : y < q) (hk : q ≤ k)
      (hm : ∀ a ∈ M, q ≤ a) (hn : M ≠ []) : ¬ Adj x y := by
    intro he
    have hp : P ≠ [] := by intro h;simp [h] at hx
    obtain ⟨hP,hS,hN,hZ,hD⟩ := splice_parts ho.1 hp
    have hnew : Path (P ++ S) := by
      refine ⟨by rw [List.head?_append,hP.1];rfl,List.nodup_append.mpr ⟨hP.2.1,hN,?_⟩,?_,?_⟩
      · rintro a ha b hb rfl;exact hD _ ha hb
      · apply hP.2.2.1.append hS
        rw [hx,hy]
        simpa using he
      · simp [hP.2.2.2,hZ]
    have hys : y ∈ S := by obtain ⟨V,hv⟩ := List.head?_eq_some_iff.mp hy;simp [hv]
    have hy0 : 0 < y := Nat.pos_of_ne_zero (fun h => hZ (h ▸ hys))
    have hprev : ∀ j, 0 < j → j < y → j ∈ P ++ S ∧
        (P ++ S).idxOf j ≤ (P ++ (M ++ S)).idxOf j := by
      intro j hj h
      have hjm : j ∉ M := fun hu => by have := hm _ hu;omega
      refine ⟨by simpa [hjm] using ho.2.1 j hj (by omega),?_⟩
      by_cases hjp : j ∈ P
      · rw [List.idxOf_append_of_mem hjp,List.idxOf_append_of_mem hjp]
      · rw [List.idxOf_append_of_notMem hjp,List.idxOf_append_of_notMem hjp,
          List.idxOf_append_of_notMem hjm];omega
    have hu := optimal_compare ho hnew (by omega : y ≤ k) hy0 hprev
      (List.mem_append.mpr (Or.inr hys))
    have hnp : y ∉ P := fun h => hD _ h hys
    have hnm : y ∉ M := fun h => hyq.not_ge (hm _ h)
    rw [List.idxOf_append_of_notMem hnp,List.idxOf_append_of_notMem hnp,
      List.idxOf_append_of_notMem hnm] at hu
    have := List.length_pos_iff.mpr hn
    omega

  let Minimal (L : List ℕ) (k : ℕ) : Prop :=
    FiniteTest L k ∧ ∀ M, FiniteTest M k → Earlier L M k

  let Excursion (L : List ℕ) (i x y : ℕ) : Prop :=
    let q := Nat.nth Nat.Prime i
    ∃ P A B S : List ℕ, ∃ z p : ℕ,
      L = P ++ (A ++ z :: (B ++ S)) ∧ P.length + A.length = i ∧
      P.getLast? = some x ∧ S.head? = some y ∧
      x < q ∧ y < q ∧ ¬Nat.Coprime x y ∧ ¬Adj x y ∧
      (∀ a ∈ A, q ≤ a) ∧ (∀ b ∈ B, q ≤ b) ∧ p.Prime ∧ q < p ∧ p ∣ z

  have obstruction {L : List ℕ} {k i : ℕ} (h : Preferred L k i)
      (hbad : ¬ Controlled L (i+1)) :
      Nat.nth Nat.Prime i ≤ k ∧ ∃ x y, Excursion L i x y := by
    unfold Controlled at hbad
    push Not at hbad
    obtain ⟨j,hj,hlt,p,hp,hd,hbig⟩ := hbad
    have hji : j = i := by
      by_contra hne
      exact hbig.not_ge (h.2.2.1 j hj (by omega) p hp hd)
    subst j
    let q := Nat.nth Nat.Prime i
    have hq : q.Prime := Nat.prime_nth_prime _
    have hf : ∀ j, ∀ hj : j < L.length, j < i → ∀ r : ℕ, r.Prime → r ∣ L[j] → r < q := by
      intro j hj hji r hr hdr
      exact lt_of_le_of_lt (h.2.2.1 _ hj hji _ hr hdr)
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime hji)
    have hk : q ≤ k := by
      by_contra! hlt'
      exact hbig.not_ge (no_large h hj le_rfl hq hlt' hp hd hf)
    have hi : i ≠ 0 := by
      obtain ⟨j,_,hj,_⟩ := fresh_product h.1.1 hj hp hd
        (fun j hj hu hdiv => hbig.not_ge (hf j hj hu _ hp hdiv).le)
      omega
    let U := L.take i
    let T := L.drop (i+1)
    have hE : L = U ++ L[i] :: T := by
      unfold U T
      rw [← List.drop_eq_getElem_cons hj,List.take_append_drop]
    have hU : U.head? = some 1 := by simp [U,List.head?_take,hi,h.1.1.1]
    have hF : ∀ a ∈ U, ¬ q ∣ a := by
      intro a ha hd
      obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp ha
      exact (Nat.lt_irrefl _ (hf j _ (by omega) q hq hd))
    have ho : Optimal (U ++ L[i] :: T) k := hE ▸ h.1
    obtain ⟨P,A,B,S,x,y,hP,hT,hx,hy,hxq,hyq,ha,hb,hc⟩ :=
      common_factor ho hU hq hk hp hbig hd hF
    have hl : U.length = i := by simp [U,min_eq_left hj.le]
    have hr : L = P ++ (A ++ L[i] :: (B ++ S)) := by
      calc L = _ := hE
           _ = _ := by rw [hP,hT,List.append_assoc]
    refine ⟨hk,x,y,P,A,B,S,L[i],p,hr,by rw [← List.length_append,← hP,hl],
      hx,hy,hxq,hyq,hc,?_,ha,hb,hp,hbig,hd⟩
    have ho' : Optimal (P ++ ((A ++ L[i] :: B) ++ S)) k := by
      simp only [List.append_assoc,List.cons_append]
      rw [← hr]
      exact h.1
    apply not_adjacent ho' hx hy hyq hk _ (by simp)
    have hz : L[i] ≠ 0 := fun hh => h.1.1.2.2.2 (hh ▸ List.getElem_mem hj)
    have hu := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd
    intro a hav
    rcases List.mem_append.mp hav with h|h
    · exact ha _ h
    rcases List.mem_cons.mp h with h|h
    · exact h.symm ▸ (le_trans hbig.le hu)
    exact hb _ h


  have finite_minimum (k : ℕ) :
      ∃ L, FiniteTest L k ∧ Optimal L k := by
    obtain ⟨L,hL,hb⟩ := short_opt k
    obtain ⟨M,hm⟩ := prefer (m := 0) hL hb (fun _ _ h => False.elim (by omega))
    exact ⟨M,finite_test hm,hm.1⟩

  have finite_iff {L : List ℕ} {k : ℕ} (h : FiniteTest L k) :
      Minimal L k ↔ Optimal L k := by
    refine ⟨fun hmin => ?_,fun ho => ⟨h,fun M hm => ho.2.2 _ hm.1 hm.2.1⟩⟩
    obtain ⟨M,hM,ho⟩ := finite_minimum k
    exact min_transfer ho h.1 h.2.1 (hmin.2 M hM)

  let Correctable (L : List ℕ) (k i : ℕ) : Prop :=
    ∃ M, FiniteTest M k ∧ Controlled M (i+1) ∧
      ∀ t, 0 < t → t ≤ k → M.idxOf t = L.idxOf t

  /- Only one more position needs to be brought within the prescribed
  bound. All visits in the inverse prefix must keep their exact times. -/
  have advance (k : ℕ)
      (test : ∀ L i x y, Minimal L k → Controlled L i →
        Nat.nth Nat.Prime i ≤ k → Excursion L i x y → Correctable L k i) :
      ∃ L, Optimal L k ∧ Controlled L L.length := by
    have aux (i : ℕ) : ∃ L, Optimal L k ∧ L.length ≤ limit k ∧ Controlled L i := by
      induction i with
      | zero =>
        obtain ⟨L,hL,hb⟩ := short_opt k
        exact ⟨L,hL,hb,fun _ _ h => False.elim (by omega)⟩
      | succ i ih =>
        obtain ⟨L,hL,hb,hc⟩ := ih
        obtain ⟨M,hm⟩ := prefer hL hb hc
        by_cases h : Controlled M (i+1)
        · exact ⟨M,hm.1,hm.2.1,h⟩
        obtain ⟨hk,x,y,he⟩ := obstruction hm h
        obtain ⟨N,hn,hc',ht⟩ := test M i x y ((finite_iff (finite_test hm)).mpr hm.1)
          hm.2.2.1 hk he
        exact ⟨N,eq_optimal hm.1 hn.1 hn.2.1 ht,hn.2.2.1,hc'⟩
    obtain ⟨L,hL,hb,hc⟩ := aux (limit k)
    exact ⟨L,hL,fun i hi _ => hc i hi (by omega)⟩

  have to_shifted {k : ℕ} (h : ∃ M, Optimal M (k+1) ∧ Controlled M M.length)
      (L : List ℕ) (hh : L.head? = some 0) (hn : L.Nodup)
      (hc : L.IsChain (fun u v => ∃ p : ℕ, p.Prime ∧ (v+1 = (u+1)*p ∨ u+1 = (v+1)*p)))
      (hk : ∀ j ≤ k, j ∈ L) :
      ∃ B : List ℕ, B.head? = some 0 ∧ B.Nodup ∧
        B.IsChain (fun u v => ∃ p : ℕ, p.Prime ∧ (v+1 = (u+1)*p ∨ u+1 = (v+1)*p)) ∧
        (∀ i (hi : i < B.length) p, p.Prime → p ∣ B[i]+1 → p ≤ Nat.nth Nat.Prime i) ∧
        (∀ j ≤ k, j ∈ B) ∧
        ∀ j ≤ k, (∀ r < j, B.idxOf r = L.idxOf r) → B.idxOf j ≤ L.idxOf j := by
    obtain ⟨M,hm,hb⟩ := h
    have hL : Path (L.map Nat.succ) := by
      refine ⟨by simp [List.head?_map,hh],hn.map Nat.succ_injective,?_,by simp⟩
      rw [List.isChain_map]
      exact hc
    have hcov : Covers (L.map Nat.succ) (k+1) := by
      rintro (_|j) hj hu
      · omega
      exact List.mem_map.mpr ⟨j,hk j (by omega),rfl⟩
    let B := M.map Nat.pred
    have he : B.map Nat.succ = M := by
      unfold B
      rw [List.map_map]
      calc
        _ = M.map id := by
          apply List.map_congr_left
          intro u hu
          have h0 : u ≠ 0 := by rintro rfl;exact hm.1.2.2.2 hu
          exact Nat.succ_pred h0
        _ = M := List.map_id _
    have hB : Path (B.map Nat.succ) := by rw [he];exact hm.1
    refine ⟨B,by simp [B,List.head?_map,hm.1.1],List.Nodup.of_map _ hB.2.1,?_,?_,?_,?_⟩
    · exact (List.isChain_map _).mp hB.2.2.1
    · intro i hi p hp hd
      rw [← he] at hb
      apply hb i (by simpa using hi) (by simpa using hi) p hp
      rwa [List.getElem_map]
    · intro j hj
      apply (List.mem_map_of_injective Nat.succ_injective).mp
      rw [he]
      exact hm.2.1 _ (by omega) (by omega)
    · intro j hj hs
      have hu := hm.2.2 _ hL hcov (j+1) (by omega) (by omega)
      rw [← he] at hu
      simp only [idx_map Nat.succ_injective] at hu
      apply hu
      rintro (_|r) hr ha
      · omega
      rw [idx_map Nat.succ_injective,idx_map Nat.succ_injective]
      exact hs _ (by omega)



  /- A two-edge path between distinct primes avoiding one is forced. -/
  have between_primes {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
      (hne : p ≠ q) (ha : a ≠ 1) (h : Adj p a) (g : Adj a q) : a = p*q := by
    obtain ⟨r,hr,h1|h1⟩ := h
    · have hd : q ∣ a := by
        obtain ⟨s,hs,h2|h2⟩ := g
        · have : q = s := (hq.dvd_iff_eq hs.ne_one).mp ⟨a,by rw [Nat.mul_comm];exact h2⟩
          subst s
          exact False.elim (ha (Nat.eq_of_mul_eq_mul_right hq.pos (by simpa using h2.symm : a*q=1*q)))
        exact ⟨s,h2⟩
      rw [h1] at hd
      have hrq := (hq.dvd_mul.mp hd).resolve_left (fun h => hne ((hp.dvd_iff_eq hq.ne_one).mp h))
      exact h1.trans (by rw [(hr.dvd_iff_eq hq.ne_one).mp hrq])
    · have hpr : p = r := (hp.dvd_iff_eq hr.ne_one).mp ⟨a,by rw [Nat.mul_comm];exact h1⟩
      subst r
      exact False.elim (ha (Nat.eq_of_mul_eq_mul_right hp.pos (by simpa using h1.symm : a*p=1*p)))

  have up_prime {p u : ℕ} (hp : p.Prime) (h : Adj p u) (hu : u ≠ 1) :
      ∃ r : ℕ, r.Prime ∧ u = p*r := by
    obtain ⟨r,hr,h1|h1⟩ := h
    · exact ⟨r,hr,h1⟩
    have hpr : p = r := (hp.dvd_iff_eq hr.ne_one).mp ⟨u,by rw [Nat.mul_comm];exact h1⟩
    subst r
    exact False.elim (hu (Nat.eq_of_mul_eq_mul_right hp.pos (by simpa using h1.symm : u*p=1*p)))

  have not_adj_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
      ¬ Adj p q := by
    intro h
    obtain ⟨r,_,he⟩ := up_prime hp h hq.ne_one
    exact hne ((hq.dvd_iff_eq hp.ne_one).mp ⟨r,he⟩).symm

  have prime_four {p u v : ℕ} (hp : p.Prime) (hp2 : 2 < p)
      (hu : u ≠ 1) (hv : v ≠ 2) (ha : Adj p u) (hb : Adj u v) (hc : Adj v 4) :
      u = p*2 ∧ v = p*4 := by
    obtain ⟨r,hr,rfl⟩ := up_prime hp ha hu
    have hcop : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.mpr (by
      intro hd
      have h := hp.dvd_of_dvd_pow (m := 2) (n := 2) hd
      have := Nat.le_of_dvd (by decide : 0 < 2) h;omega)
    have he : ∃ s : ℕ, s.Prime ∧ v = 4*s := by
      obtain ⟨s,hs,h|h⟩ := hc
      · have h2 := hs.dvd_of_dvd_pow (m := 2) (n := 2) (show s ∣ 4 from ⟨v,by rw [Nat.mul_comm];exact h⟩)
        have := Nat.le_of_dvd (by decide : 0 < 2) h2
        have hh := hs.two_le
        have : s = 2 := by omega
        subst s
        omega
      exact ⟨s,hs,h⟩
    obtain ⟨s,hs,rfl⟩ := he
    obtain ⟨d,hd,h|h⟩ := hb
    · have hp4 : p ∣ 4*s := ⟨r*d,by rw [← Nat.mul_assoc];exact h⟩
      have hs' : s = p := (hs.dvd_iff_eq hp.ne_one).mp
        (hcop.dvd_of_dvd_mul_left hp4)
      subst s
      rw [Nat.mul_comm 4, Nat.mul_assoc] at h
      have h4 : 4 = r*d := Nat.eq_of_mul_eq_mul_left hp.pos h
      have hr2 := hr.dvd_of_dvd_pow (m := 2) (n := 2) (show r ∣ 4 from ⟨d,h4⟩)
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hr2
      have hge := hr.two_le
      exact ⟨by rw [show r = 2 by omega],Nat.mul_comm _ _⟩
    · have h4 : 4 ∣ p*r := ⟨s*d,by rw [← Nat.mul_assoc];exact h⟩
      have h4r : 4 ∣ r := hcop.symm.dvd_of_dvd_mul_left h4
      have : r = 4 := (hr.dvd_iff_eq (by decide : 4 ≠ 1)).mp h4r
      subst r
      exact False.elim ((by decide : ¬ Nat.Prime 4) hr)

  have path12 : Path [1,2,6,3,15,5,10,20,4,28,14,7] := by
    refine ⟨rfl,by decide,?_,by decide⟩
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨⟨2,by decide,Or.inl rfl⟩,⟨3,by decide,Or.inl rfl⟩,⟨2,by decide,Or.inr rfl⟩,
      ⟨5,by decide,Or.inl rfl⟩,⟨3,by decide,Or.inr rfl⟩,⟨2,by decide,Or.inl rfl⟩,
      ⟨2,by decide,Or.inl rfl⟩,⟨5,by decide,Or.inr rfl⟩,⟨7,by decide,Or.inl rfl⟩,
      ⟨2,by decide,Or.inr rfl⟩,⟨2,by decide,Or.inr rfl⟩⟩

  have prime_pair {T : List ℕ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
      (hc : (p :: T).IsChain Adj) (ho : 1 ∉ T) (hm : q ∈ T) (hi : T.idxOf q ≤ 1) :
      ∃ U, T = p*q :: q :: U := by
    cases T with
    | nil => simp at hm
    | cons a T =>
      obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp hc
      have he : a ≠ q := by rintro rfl;exact not_adj_primes hp hq hne ha
      cases T with
      | nil => simp [Ne.symm he] at hm
      | cons b T =>
        have hb : b = q := by
          by_contra hb
          simp [he,hb] at hi
        subst b
        have han : a ≠ 1 := by rintro rfl;exact ho (by simp)
        exact ⟨T,by rw [between_primes hp hq hne han ha (List.isChain_cons_cons.mp hc).1]⟩


  have compare12 {L : List ℕ} {k q : ℕ} (h : Optimal L k)
      (hq : 0 < q) (hk : q ≤ k) (hle : q ≤ 7)
      (hp : ∀ i, 0 < i → i < q →
        [1,2,6,3,15,5,10,20,4,28,14,7].idxOf i ≤ L.idxOf i) :
      L.idxOf q ≤ [1,2,6,3,15,5,10,20,4,28,14,7].idxOf q := by
    have hc : Covers [1,2,6,3,15,5,10,20,4,28,14,7] 7 := by
      intro i hi hu;interval_cases i <;> decide
    exact optimal_compare h path12 hk hq
      (fun i a b => ⟨hc i a (by omega),hp i a b⟩) (hc q hq hle)

  have first_four {L : List ℕ} {k : ℕ} (h : Optimal L k) (hk : 3 ≤ k) :
      ∃ T, L = 1::2::6::3::T := by
    obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp h.1.1
    have hi := compare12 h (q := 2) (by decide) (by omega) (by decide) (by
      intro i hi hu;interval_cases i; simp)
    have hm := h.2.1 2 (by decide) (by omega)
    cases T with
    | nil => simp at hm
    | cons a T =>
      have ha : a = 2 := by by_contra he;simp [he] at hi
      subst a
      have hu := compare12 h (q := 3) (by decide) hk (by decide)
        (by intro i hi hu;interval_cases i <;> simp)
      have hm := h.2.1 3 (by decide) hk
      have hc := (List.isChain_cons_cons.mp h.1.2.2.1).2
      have ho := (List.nodup_cons.mp h.1.2.1).1
      obtain ⟨U,he⟩ := prime_pair Nat.prime_two Nat.prime_three (by decide)
        hc (by simpa using ho) (by simpa using hm) (by simp at hu;omega)
      exact ⟨U,by rw [he]⟩

  have lower_four {T : List ℕ} (h : Path (1::2::6::3::T)) (hm : 4 ∈ T) :
      4 ≤ T.idxOf 4 := by
    cases T with
    | nil => simp at hm
    | cons z T =>
      have hn := h.2.1
      simp only [List.nodup_cons,List.mem_cons] at hn
      have hz : z ≠ 1 := by rintro rfl;tauto
      have hz6 : z ≠ 6 := by rintro rfl;tauto
      have hc := h.2.2.1
      simp only [List.isChain_cons_cons] at hc
      obtain ⟨p,hp,rfl⟩ := up_prime Nat.prime_three hc.2.2.2.1 hz
      have hp2 : p ≠ 2 := by rintro rfl;contradiction
      have hz4 : 3*p ≠ 4 := by omega
      have hi := List.idxOf_lt_length_of_mem (l := T) (a := 4) (by simpa [Ne.symm hz4] using hm)
      have htake := List.take_succ_eq_append_getElem hi
      rw [List.getElem_idxOf hi] at htake
      have hc' : (3*p :: (T.take (T.idxOf 4) ++ [4])).IsChain Adj := by
        rw [← htake]
        refine ((List.isChain_append (l₂ := T.drop (T.idxOf 4+1))).mp ?_).1
        rw [List.cons_append,List.take_append_drop]
        exact hc.2.2.2.2
      let f : ℕ → ℤ := fun i => if i = 2 then -1 else 1
      have hle := weight_path f (fun i => by unfold f;split <;> decide)
        (mul_ne_zero (show 3 ≠ (0:ℕ) by decide) hp.ne_zero) _ hc'
      rw [factor_sum (by decide : 3 ≠ (0:ℕ)) hp,show f p = 1 from if_neg hp2,
          show ((3:ℕ).primeFactorsList.map f).sum = 1 by rw [Nat.primeFactorsList_prime Nat.prime_three];rfl,
          show ((4:ℕ).primeFactorsList.map f).sum = -2 by
            rw [show (4:ℕ) = 2*2 by rfl,factor_sum (by decide : (2:ℕ) ≠ 0) Nat.prime_two,
              Nat.primeFactorsList_prime Nat.prime_two];rfl,
          List.length_take,min_eq_left hi.le] at hle
      simp [hz4]
      omega

  have first_six {L : List ℕ} {k : ℕ} (h : Optimal L k) (hk : 5 ≤ k) :
      ∃ T, L = 1::2::6::3::15::5::T ∧ T.idxOf 4 = 2 := by
    obtain ⟨T,rfl⟩ := first_four h (by omega)
    have hm : 4 ∈ T := by simpa using h.2.1 4 (by decide) (by omega)
    have lo := lower_four h.1 hm
    have hi := compare12 h (q := 4) (by decide) (by omega) (by decide)
      (by intro i hi hu;interval_cases i <;> simp)
    have hu := compare12 h (q := 5) (by decide) hk (by decide)
      (by intro i hi hu;interval_cases i <;> simp; omega)
    have hc := h.1.2.2.1
    simp only [List.isChain_cons_cons] at hc
    have ho := (List.nodup_cons.mp h.1.2.1).1
    have h5 := h.2.1 5 (by decide) hk
    obtain ⟨U,rfl⟩ := prime_pair Nat.prime_three (show Nat.Prime 5 by decide) (by decide)
      hc.2.2.2 (by simpa using ho) (by simpa using h5) (by simp at hu;omega)
    refine ⟨U,rfl,?_⟩
    norm_num at hi lo
    omega


  have idx_two {T : List ℕ} {m : ℕ} (hm : m ∈ T) (hi : T.idxOf m = 2) :
      ∃ a b U, T = a :: b :: m :: U := by
    have t := List.idxOf_lt_length_of_mem hm
    obtain ⟨a,T,rfl⟩ := List.exists_cons_of_ne_nil (show T ≠ [] by rintro rfl;simp at hm)
    cases T with
    | nil => simp at t;omega
    | cons b T =>
      cases T with
      | nil => simp at t;omega
      | cons c T =>
        have he := List.getElem_idxOf t
        simp only [hi] at he
        exact ⟨a,b,T,by change c=m at he;rw [he]⟩

  have first_nine {L : List ℕ} {k : ℕ} (h : Optimal L k) (hk : 5 ≤ k) :
      ∃ T, L = 1::2::6::3::15::5::10::20::4::T := by
    obtain ⟨T,rfl,ht⟩ := first_six h hk
    have hm : 4 ∈ T := by simpa using h.2.1 4 (by decide) (by omega)
    obtain ⟨a,b,B,rfl⟩ := idx_two hm ht
    have hn := h.1.2.1
    have h1 := (List.nodup_cons.mp hn).1
    have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    have ha : a ≠ 1 := by rintro rfl;simp at h1
    have hb : b ≠ 2 := by rintro rfl;simp at h2
    have hc := ((List.isChain_append (l₁ := [1,2,6,3,15]) (l₂ := 5::a::b::4::B)).mp h.1.2.2.1).2.1
    simp only [List.isChain_cons_cons] at hc
    obtain ⟨rfl,rfl⟩ := prime_four (by decide : Nat.Prime 5) (by decide) ha hb
      hc.1 hc.2.1 hc.2.2.1
    exact ⟨B,rfl⟩

  have lower_seven {T : List ℕ} (h : (4::T).IsChain Adj) (hm : 7 ∈ T) :
      2 ≤ T.idxOf 7 := by
    have hi := List.idxOf_lt_length_of_mem hm
    have htake := List.take_succ_eq_append_getElem hi
    rw [List.getElem_idxOf hi] at htake
    have hc : (4 :: (T.take (T.idxOf 7) ++ [7])).IsChain Adj := by
      rw [← htake]
      refine ((List.isChain_append (l₂ := T.drop (T.idxOf 7+1))).mp ?_).1
      rw [List.cons_append,List.take_append_drop]
      exact h
    let f : ℕ → ℤ := fun i => if i = 2 then 1 else -1
    have hle := weight_path f (fun i => by unfold f;split <;> decide) (by decide : 4 ≠ (0:ℕ)) _ hc
    rw [show ((4:ℕ).primeFactorsList.map f).sum = 2 by
          rw [show (4:ℕ) = 2*2 by rfl,factor_sum (by decide : (2:ℕ) ≠ 0) Nat.prime_two,
            Nat.primeFactorsList_prime Nat.prime_two];rfl,
        show ((7:ℕ).primeFactorsList.map f).sum = -1 by
          rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 7)];rfl,
        List.length_take,min_eq_left hi.le] at hle
    omega

  have first_twelve {L : List ℕ} {k : ℕ} (h : Optimal L k) (hk : 7 ≤ k) :
      ∃ T, L = [1,2,6,3,15,5,10,20,4,28,14,7] ++ T := by
    obtain ⟨T,rfl⟩ := first_nine h (by omega)
    have hc := ((List.isChain_append (l₁ := [1,2,6,3,15,5,10,20])
      (l₂ := 4::T)).mp h.1.2.2.1).2.1
    have hm : 7 ∈ T := by simpa using h.2.1 7 (by decide) hk
    have hh := lower_seven hc hm
    have hi := compare12 h (q := 7) (by decide) hk (by decide)
      (by intro i hi hu;interval_cases i <;> simp)
    have he : T.idxOf 7 = 2 := by simp at hi;omega
    obtain ⟨a,b,B,rfl⟩ := idx_two hm he
    have hn := h.1.2.1
    have h1 := (List.nodup_cons.mp hn).1
    have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    have hb : b ≠ 1 := by rintro rfl;simp at h1
    have ha : a ≠ 2 := by rintro rfl;simp at h2
    simp only [List.isChain_cons_cons] at hc
    obtain ⟨rfl,rfl⟩ := prime_four (by decide : Nat.Prime 7) (by decide) hb ha
      (adj_rev hc.2.2.1) (adj_rev hc.2.1) (adj_rev hc.1)
    exact ⟨B,rfl⟩


  have prior {L : List ℕ} {k n : ℕ} (h : Optimal L k) (hn : n ≤ k) :
      Optimal L n := by
    refine ⟨h.1,fun j a b => h.2.1 j a (b.trans hn),?_⟩
    intro M hm hc j hj hu he
    obtain ⟨B,hb,hk⟩ := extend_path hm k
    have hp := h.2.2 _ hb hk j hj (hu.trans hn) (by
      intro i hi ht
      rw [List.idxOf_append_of_mem (hc i hi (by omega))]
      exact he i hi ht)
    rwa [List.idxOf_append_of_mem (hc j hj hu)] at hp

  have first_bound : Controlled [1,2,6,3,15,5,10,20,4,28,14,7] 12 := by
    intro i hi h p hp hd
    let L : List ℕ := [1,2,6,3,15,5,10,20,4,28,14,7]
    have hpos : 0 < L[i] := by
      have := List.getElem_mem (l := L) hi
      exact Nat.pos_of_ne_zero (fun e => path12.2.2.2 (e ▸ this))
    have hle : p ≤ L[i] := Nat.le_of_dvd hpos hd
    have hx : L[i] ≤ 28 := by interval_cases i <;> norm_num [L]
    have htest : ∀ i : Fin 12, ∀ p : Fin 29, p.val.Prime → p.val ∣ L[i.val] →
        p.val ≤ (if i.val ≤ 1 then 2 else if i.val ≤ 3 then 3 else 7) := by
      decide +kernel
    have ht := htest ⟨i,h⟩ ⟨p,by omega⟩ hp hd
    simp only at ht
    have h0 := (Nat.prime_nth_prime i).two_le
    split_ifs at ht with a b
    · omega
    · have hh := Nat.nth_monotone Nat.infinite_setOfPred_prime (show 1 ≤ i by omega)
      rw [Nat.nth_prime_one_eq_three] at hh
      exact ht.trans hh
    · have hh := Nat.nth_monotone Nat.infinite_setOfPred_prime (show 3 ≤ i by omega)
      rw [Nat.nth_prime_three_eq_seven] at hh
      exact ht.trans hh

  have initial_control {L : List ℕ} {k : ℕ} (ho : Optimal L k) (hk : 7 ≤ k) :
      Controlled L 12 := by
    obtain ⟨T,rfl⟩ := first_twelve ho hk
    intro j hj hu
    have hlt : j < [1,2,6,3,15,5,10,20,4,28,14,7].length := hu
    rw [List.getElem_append_left hlt]
    exact first_bound j hlt hu

  have prime_12 : Nat.nth Nat.Prime 12 = 41 := by
    have h : Nat.count Nat.Prime 41 = 12 := by decide +kernel
    rw [← h]
    exact Nat.nth_count (by decide : Nat.Prime 41)

  /- The finite comparison is unconditional through label 40. -/
  have through_forty (k : ℕ) (hk : k ≤ 40) :
      ∃ L, Optimal L k ∧ Controlled L L.length := by
    have hu : max 7 k ≤ 40 := by omega
    obtain ⟨L,ho,hb⟩ := advance (max 7 k) (by
      intro L i x y hmin _ hi _
      have ht : i < 12 := by
        by_contra! h
        have hh := (Nat.nth_monotone Nat.infinite_setOfPred_prime h).trans hi
        rw [prime_12] at hh
        omega
      have hc := initial_control ((finite_iff hmin.1).mp hmin) (le_max_left 7 k)
      exact ⟨L,hmin.1,fun j hj h => hc j hj (by omega),fun _ _ _ => rfl⟩)
    exact ⟨L,prior ho (le_max_right 7 k),hb⟩

  intro h1 h2 L k hh hn hc hk
  apply to_shifted _ L hh hn hc hk
  by_cases he : k+1 ≤ 40
  · exact through_forty _ he
  apply advance
  intro M i x y hm hc' hi hx
  by_cases hl : i < 12
  · have ht := initial_control ((finite_iff hm.1).mp hm) (by omega)
    exact ⟨M,hm.1,fun j hj h => ht j hj (by omega),fun _ _ _ => rfl⟩
  by_cases hd : x ∣ y ∨ y ∣ x
  · exact h1 _ _ _ _ _ (by omega) hi hm hc' hx hd
  exact h2 _ _ _ _ _ (by omega) hi hm hc' hx (fun h => hd (Or.inl h))
    (fun h => hd (Or.inr h))

end OMA.R_oeis_a300012_R1_H2_R1
