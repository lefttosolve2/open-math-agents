import OMAStatements.S_oeis_a163846

/-!
Sun's two-tree conjecture.  A reduction to arithmetic of symmetric
prime pairs, without graph connectivity or orbit hypotheses.

A prefix ending at a prime r in one residue class is connected if the
prime pairs for the earlier centres in that class can all be chosen
inside [5,r]. Only the final half of the interval needs an extra bound.
Conversely we prove the unrestricted pair hypothesis is necessary,
including when the candidate set defining the infimum could be empty.

See OEIS A163846 and Left to Solve notes #957262 and #961443 for
earlier orbit-based approaches. Credit: @tibbar213.
-/

namespace OMA.R_oeis_a163846_R1

open OMA.S_oeis_a163846 Relation

/-- Each prime centre above 7 has a nontrivial symmetric prime pair
with both endpoints above 3. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p →
  ∃ q : ℕ, p < q ∧ q + 5 ≤ 2*p ∧ q.Prime ∧ (2*p-q).Prime

/-- Arbitrarily large prime endpoints in each class with symmetric
pairs confined to the prefix for all centres in its upper half. -/
def H2 : Prop := ∀ c : ℕ, c = 1 ∨ c = 2 → ∀ N : ℕ,
  ∃ r : ℕ, N < r ∧ r.Prime ∧ r % 3 = c ∧
    ∀ p : ℕ, p.Prime → 7 < p → p % 3 = c → p < r → r+5 < 2*p →
      ∃ q : ℕ, p < q ∧ q ≤ r ∧ q.Prime ∧ (2*p-q).Prime

lemma residue {p : ℕ} (hp : p.Prime) (h : 3 < p) : p%3 = 1 ∨ p%3 = 2 := by
  have hn : p % 3 ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with e | e <;> omega
  omega

lemma get_pair {p : ℕ} (h : g p ≠ 0) :
    (g p).Prime ∧ p < g p ∧ g p < 2*p ∧ (2*p-g p).Prime := by
  let S := {q : ℕ | q.Prime ∧ p < q ∧ q < 2*p ∧ (2*p-q).Prime}
  have hn : S.Nonempty := by
    by_contra he
    apply h
    change sInf S = 0
    rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty]
  exact Nat.sInf_mem hn

lemma below {p q : ℕ} (h : p < q) (hq : q.Prime) (ht : (2*p-q).Prime) :
    g p ≠ 0 ∧ g p ≤ q := by
  let S := {u : ℕ | u.Prime ∧ p < u ∧ u < 2*p ∧ (2*p-u).Prime}
  have hu : 0 < 2*p-q := ht.pos
  have hm : q ∈ S := ⟨hq,h,by omega,ht⟩
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨q,hm⟩
  exact ⟨hs.1.ne_zero,Nat.sInf_le hm⟩

lemma early : g 5 = 7 ∧ g 7 = 11 := by
  obtain ⟨hn,hb⟩ := below (show 5 < 7 by decide) (by decide) (by decide)
  obtain ⟨hm,hc⟩ := below (show 7 < 11 by decide) (by decide) (by decide)
  have h := get_pair hn
  have k := get_pair hm
  have e : ∀ n : ℕ, n < 12 → n.Prime → 5 < n → n = 7 ∨ n = 11 := by decide
  have := e (g 5) (by omega) h.1 (by omega)
  have := e (g 7) (by omega) k.1 (by omega)
  omega

lemma normalize {R : ℕ → ℕ → Prop} (lift : ∀ x y : ℕ, x ≤ 11 → y ≤ 11 → Adj x y → R x y)
    {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    ∃ q : ℕ, q.Prime ∧ 7 < q ∧ q ≤ max p 11 ∧ (C p ↔ q%3 = 2) ∧ ReflTransGen R p q := by
  by_cases h7 : 7 < p
  · exact ⟨p,hp,h7,by omega,by unfold C; omega,.refl⟩
  have e : ∀ n : ℕ, n < 8 → n.Prime → 3 < n → n = 5 ∨ n = 7 := by decide
  have a : Adj 5 7 := ⟨by decide,by decide,by decide,by decide,.inl early.1⟩
  have b : Adj 7 11 := ⟨by decide,by decide,by decide,by decide,.inl early.2⟩
  refine ⟨11,by decide,by decide,by omega,?_,?_⟩
  · unfold C; rcases e p (by omega) hp h with e|e <;> omega
  · rcases e p (by omega) hp h with rfl|rfl
    · exact .head (lift 5 7 (by decide) (by decide) a) (.single (lift 7 11 (by decide) (by decide) b))
    · exact .single (lift 7 11 (by decide) (by decide) b)

lemma step {p q : ℕ} (h : 7 < p) (hp : p.Prime)
    (hv : p < q ∧ q+5 ≤ 2*p ∧ q.Prime ∧ (2*p-q).Prime) :
    p < g p ∧ g p ≤ q ∧ (g p).Prime ∧ g p%3 = p%3 ∧ Adj p (g p) := by
  obtain ⟨hn,hb⟩ := below hv.1 hv.2.2.1 hv.2.2.2
  obtain ⟨ht,ha,_,he⟩ := get_pair hn
  have hm := residue hp (by omega)
  have hi := residue ht (by omega)
  have hj := residue he (by omega)
  exact ⟨ha,hb,ht,by omega,hp,ht,by omega,by omega,.inl rfl⟩

lemma forward (h₁ : H1) {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    C p ↔ C (g p) := by
  by_cases ha : 7 < p
  · obtain ⟨q,hq⟩ := h₁ p hp ha
    obtain ⟨hpg,_,_,e,_⟩ := step ha hp hq
    unfold C; omega
  have e : ∀ n : ℕ, n < 8 → n.Prime → 3 < n → n = 5 ∨ n = 7 := by decide
  rcases e p (by omega) hp h with rfl|rfl <;> simp [early.1,early.2,C]

lemma colors (h₁ : H1) {p q : ℕ} (h : ReflTransGen Adj p q) : C p ↔ C q := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨ha,hb,hc,hd,e|e⟩ := h
    · exact ih.trans (e ▸ forward h₁ ha hc)
    · exact ih.trans (e ▸ (forward h₁ hb hd).symm)

lemma reversePath {p q : ℕ} (h : ReflTransGen Adj p q) : ReflTransGen Adj q p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨ha,hb,hc,hd,e⟩ := h
    exact .head ⟨hb,ha,hd,hc,e.symm⟩ ih


/-- A sink has a bounded connected component. We keep the stronger
invariant that all iterates of the current vertex are bounded. -/
lemma sink {p q : ℕ} (hp : g p = 0) (h : ReflTransGen Adj p q) : q ≤ p := by
  have hz : g 0 = 0 := by
    by_contra hf
    have := get_pair hf
    omega
  suffices ∀ n : ℕ, g^[n] q ≤ p from this 0
  induction h with
  | refl =>
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k =>
      rw [Function.iterate_succ_apply, hp, Function.iterate_fixed hz]
      exact Nat.zero_le _
  | @tail a b _ h ih =>
    rcases h with ⟨ha,hb,_,_,he|he⟩
    · intro n
      rw [← he]
      exact ih (n+1)
    · intro n
      cases n with
      | zero =>
        have hne : g b ≠ 0 := by rw [he]; exact ha.ne_zero
        have hl := (get_pair hne).2.1
        rw [he] at hl
        exact hl.le.trans (ih 0)
      | succ k =>
        rw [Function.iterate_succ_apply, he]
        exact ih k

/-- In particular, the pair hypothesis is forced by Sun's conjecture.
This proof does not postulate existence of g at any vertex. -/
theorem necessary (H : type_of% @OMA.S_oeis_a163846.main) : H1 := by
  intro p hp h
  have hres := residue hp (by omega)
  have hc : (p%3).Coprime 3 := by
    rcases hres with e|e <;> rw [e] <;> decide
  obtain ⟨r,hr,hrp,he⟩ := Nat.forall_exists_prime_gt_and_modEq p (by decide) hc
  have hmod : r%3 = p%3 := by simpa [Nat.ModEq] using he
  have hn : g p ≠ 0 := by
    intro hz
    have hpath := (H p r hp hrp (by omega) (by omega)).2 (by unfold C; omega)
    exact (not_le.mpr hr) (sink hz hpath)
  obtain ⟨hg,hl,hi,hb⟩ := get_pair hn
  have ha : Adj p (g p) := ⟨hp,hg,by omega,by omega,.inl rfl⟩
  have hs := (H p (g p) hp hg (by omega) (by omega)).1 (.single ha)
  have hgr := residue hg (by omega)
  have ht := hg.odd_of_ne_two (by omega)
  have ht' := Nat.odd_iff.mp ht
  have hu := hb.two_le
  have hfour : 2*p-g p ≠ 4 := by omega
  unfold C at hs
  exact ⟨g p,hl,by omega,hg,hb⟩

/-- Pair witnesses in a single prefix suffice. Their endpoints need not
be the smallest possible ones. -/
lemma connectPrefix {R : ℕ → ℕ → Prop} {r c : ℕ}
    (lift : ∀ x y : ℕ, x ≤ r → y ≤ r → Adj x y → R x y)
    (pairs : ∀ p : ℕ, p.Prime → 7 < p → p%3 = c → p < r →
      ∃ q : ℕ, p < q ∧ q+5 ≤ 2*p ∧ q.Prime ∧ (2*p-q).Prime ∧ q ≤ r)
    (p : ℕ) (hp : p.Prime) (h : 7 < p) (hc : p%3 = c) (hle : p ≤ r) :
    ReflTransGen R p r := by
  by_cases he : p = r
  · subst p; exact .refl
  obtain ⟨q,hq,hu,hqp,hb,hrt⟩ := pairs p hp h hc (by omega)
  obtain ⟨hl,hs,hg,hgc,ha⟩ := step h hp ⟨hq,hu,hqp,hb⟩
  exact .head (lift p (g p) hle (by omega) ha)
    (connectPrefix lift pairs (g p) hg (by omega) (hgc.trans hc) (by omega))
termination_by r-p
decreasing_by omega

lemma join_large (h₁ : H1) (h₂ : H2) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 7 < p) (hb : 7 < q) (hc : p%3 = q%3) :
    ReflTransGen Adj p q := by
  obtain ⟨r,hr,_,_,hw⟩ := h₂ _ (residue hp (by omega)) (max p q)
  have pairs : ∀ x : ℕ, x.Prime → 7 < x → x%3 = p%3 → x < r →
      ∃ y : ℕ, x < y ∧ y+5 ≤ 2*x ∧ y.Prime ∧ (2*x-y).Prime ∧ y ≤ r := by
    intro x hx h7 hxc hxr
    by_cases ht : r+5 < 2*x
    · obtain ⟨y,h,hy,hyp,hb⟩ := hw x hx h7 hxc hxr ht
      exact ⟨y,h,by omega,hyp,hb,hy⟩
    obtain ⟨y,h,hy,hyp,hb⟩ := h₁ x hx h7
    exact ⟨y,h,hy,hyp,hb,by omega⟩
  have lift : ∀ x y : ℕ, x ≤ r → y ≤ r → Adj x y → Adj x y := fun _ _ _ _ h => h
  exact (connectPrefix lift pairs p hp ha rfl (by omega)).trans
    (reversePath (connectPrefix lift pairs q hq hb hc.symm (by omega)))

/-- The gcd test takes the place of repeated trial division. -/
lemma fast (p : ℕ) (hp : p < 10000) :
    (if p ≤ 100 then p.Prime else Nat.gcd p (Nat.factorial 100) = 1) ↔ p.Prime := by
  split
  · rfl
  rename_i h
  change Nat.Coprime p (Nat.factorial 100) ↔ p.Prime
  refine ⟨fun hc => ?_, fun hq => hq.coprime_factorial_of_lt (by omega)⟩
  have he := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  nlinarith

/- For each centre the kernel searches for a prime pair at distance
6 through 306. The small blocks keep the bounded quantifiers shallow. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
lemma cert :
    let P := fun x : ℕ => if x ≤ 100 then x.Prime else Nat.gcd x (Nat.factorial 100) = 1
    ∀ a : ℕ, a < 100 → ∀ b : ℕ, b < 100 →
    let p := a*100+b
    7 < p → P p →
    p < (if p%3 = 1 then 9931 else 9623) →
    ∃ j < 51, 6*(j+1)+5 ≤ p ∧ p + 6*(j+1) ≤ (if p%3 = 1 then 9931 else 9623) ∧
      P (p + 6*(j+1)) ∧ P (p - 6*(j+1)) := by
  decide +kernel

lemma certifiedPair (z : ℕ) (hz : z.Prime) (h : 7 < z)
    (hzr : z < (if z%3 = 1 then 9931 else 9623)) :
    ∃ q : ℕ, z < q ∧ q+5 ≤ 2*z ∧ q.Prime ∧ (2*z-q).Prime ∧
      q ≤ (if z%3 = 1 then 9931 else 9623) := by
  have hzm : z < 10000 := by split at hzr <;> omega
  have hv := cert (z/100) (by omega) (z%100) (by omega)
  dsimp only at hv
  rw [show z/100*100+z%100=z by omega] at hv
  obtain ⟨j,_,hl,hu,hq1,hq2⟩ := hv h ((fast z hzm).mpr hz) hzr
  exact ⟨z+6*(j+1),by omega,by omega,
    (fast _ (by split at hu <;> omega)).mp hq1,
    by rw [show 2*z-(z+6*(j+1)) = z-6*(j+1) by omega]; exact (fast _ (by omega)).mp hq2,hu⟩

/-- Edges confined below the stated cap cannot change color.
For centres at least 9623 the lower endpoint is automatically at least 5. -/
lemma finiteEdge {x y : ℕ} (hx : x.Prime) (h3 : 3 < x) (hy : y.Prime)
    (hb : y ≤ 19241) (e : g x = y) : C x ↔ C y := by
  subst y
  by_cases h : 7 < x
  · have he : ∃ q : ℕ, x < q ∧ q+5 ≤ 2*x ∧ q.Prime ∧ (2*x-q).Prime := by
      by_cases hm : x < 9623
      · obtain ⟨q,hu,ht,hq,hb,_⟩ := certifiedPair x hx h (by split <;> omega)
        exact ⟨q,hu,ht,hq,hb⟩
      obtain ⟨_,ha,_,hc⟩ := get_pair hy.ne_zero
      exact ⟨g x,ha,by omega,hy,hc⟩
    obtain ⟨q,hq⟩ := he
    obtain ⟨ha,_,_,hm,_⟩ := step h hx hq
    unfold C; omega
  have hv : ∀ n : ℕ, n < 8 → n.Prime → 3 < n → n = 5 ∨ n = 7 := by decide
  rcases hv x (by omega) hx h3 with rfl|rfl <;> simp [early.1,early.2,C]

/-- The exact equivalence for starts up to 9623 in any induced graph
cut off between 9931 and 19241. Neither open hypothesis is used. -/
theorem verified {p q B : ℕ} (hlo : 9931 ≤ B) (hhi : B ≤ 19241)
    (hp : p.Prime) (hq : q.Prime) (ha : 3 < p) (hb : 3 < q)
    (hp' : p ≤ 9623) (hq' : q ≤ 9623) :
    ReflTransGen (fun x y => Adj x y ∧ x ≤ B ∧ y ≤ B) p q ↔ (C p ↔ C q) := by
  classical
  let R := fun x y : ℕ => Adj x y ∧ x ≤ B ∧ y ≤ B
  have keep {x y : ℕ} (h : ReflTransGen R x y) : C x ↔ C y := by
    induction h with
    | refl => rfl
    | tail _ h ih =>
      rcases h with ⟨⟨hu,hv,h3,h4,e|e⟩,h1,h2⟩
      · exact ih.trans (finiteEdge hu h3 hv (h2.trans hhi) e)
      · exact ih.trans (finiteEdge hv h4 hu (h1.trans hhi) e).symm
  refine ⟨keep,fun hc => ?_⟩
  have lift {r : ℕ} (hr : r ≤ B) : ∀ x y : ℕ, x ≤ r → y ≤ r → Adj x y → R x y :=
    fun _ _ u v h => ⟨h,u.trans hr,v.trans hr⟩
  have reach {x : ℕ} (hx : x.Prime) (h3 : 3 < x) (hm : x ≤ 9623) :
      ReflTransGen R x (if C x then 9623 else 9931) := by
    obtain ⟨y,hy,h7,hm',hco,hpath⟩ := normalize (lift (r:=11) (by omega)) hx h3
    have hmax : y ≤ 9623 := by omega
    have hyc := residue hy (by omega)
    have hl : (if C x then 9623 else 9931) ≤ B := by split <;> omega
    refine hpath.trans (connectPrefix (c:=y%3) (lift hl) ?_ y hy h7 rfl (by split <;> omega))
    intro z hz h hz3 hzr
    have he : (if C x then 9623 else 9931) = (if z%3=1 then 9931 else 9623) := by
      rcases hyc with e|e <;> simp [hco,hz3,e]
    rw [he] at hzr ⊢
    exact certifiedPair z hz h hzr
  have back {x y : ℕ} (h : ReflTransGen R x y) : ReflTransGen R y x := by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨⟨hu,hv,h3,h4,e⟩,a,b⟩ := h
      exact .head ⟨⟨hv,hu,h4,h3,e.symm⟩,b,a⟩ ih
  have h := reach hp ha hp'
  rw [propext hc] at h
  exact h.trans (back (reach hq hb hq'))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a163846.main := by
  intro h₁ h₂ p q hp hq ha hb
  refine ⟨colors h₁,fun hc => ?_⟩
  have lift : ∀ x y : ℕ, x ≤ 11 → y ≤ 11 → Adj x y → Adj x y := fun _ _ _ _ h => h
  obtain ⟨x,hx,h7x,_,ex,ax⟩ := normalize lift hp ha
  obtain ⟨y,hy,h7y,_,ey,ay⟩ := normalize lift hq hb
  have hxc := residue hx (by omega)
  have hyc := residue hy (by omega)
  have he := ex.symm.trans (hc.trans ey)
  exact ax.trans ((join_large h₁ h₂ hx hy h7x h7y (by omega)).trans (reversePath ay))

end OMA.R_oeis_a163846_R1

