import OMAStatements.S_mo_513849

-- Reduction mo-513849.R1 of Ramsey numbers when each color has small chromatic number
-- Credit: @SOL644

/-!
# A simultaneous matching obstruction for Sawin's density question

In a putative positive-density sequence, select nearly flat steps of the
normalized extremal function. Write n = F(j,k) and m = F(j,k-1).
The excess j*m - n can be made smaller than n/(D*k) for arbitrarily
large fixed D. Every independent set in any one color has size at most m,
by deleting that color. Hall's theorem then gives matchings between *every*
pair of its label classes, simultaneously for all k colors.

H1 is the finite matching lemma (add m - |B| dummy vertices on the right).
H2 asks for an obstruction involving only finite colorings with these
matchings. It has no extremality assumption or limiting quantities.
Each class has size at most m, so each matching misses at most j*m - n
vertices on either side. For fixed j the union of the missed sets over
all colors and label pairs has size at most j*(j-1)*n/D.

The case j=3 admits cyclic examples of density at least 1/2, see
Yuanhongde Wang, https://doi.org/10.5281/zenodo.24922207, mo-513849, §2.
The open obstruction in H2 concerns a fixed j at least four.
-/

namespace OMA.R_mo_513849_R1

open OMA.S_mo_513849 Finset Filter

/-- A large matching between two independent sets in a graph with independence number ≤ m. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (R : Fin n → Fin n → Prop), (∀ x y, R x y → R y x) →
    (∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R x y) → S.card ≤ m) →
    ∀ A B : Finset (Fin n), Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ R x y) →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y) →
      ∃ S : Finset (Fin n), S ⊆ A ∧ ∃ f : Fin n → Fin n,
        Set.InjOn f S ∧ (∀ x ∈ S, f x ∈ B ∧ R x (f x)) ∧
        A.card + B.card ≤ m + S.card

/-- Exclude large, nearly balanced colorings carrying all the indicated matchings. -/
def H2 : Prop :=
  ∃ j : ℕ, 4 ≤ j ∧ ∀ D : ℕ, 1 ≤ D → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ n m : ℕ, j^k ≤ D*n → n ≤ j*m → D*k*(j*m-n) ≤ n →
    ∀ (c : Fin n → Fin n → Fin k) (f : Fin k → Fin n → Fin j),
      (∀ x y, c x y = c y x) →
      (∀ i x y z, x ≠ y → y ≠ z → x ≠ z →
        ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
      (∀ i x y, x ≠ y → c x y = i → f i x ≠ f i y) →
      (∀ i a, #{x | f i x = a} ≤ m) →
      (∀ i a b, a ≠ b →
        ∃ S : Finset (Fin n), S ⊆ (univ.filter fun x => f i x = a) ∧ ∃ g : Fin n → Fin n,
          Set.InjOn g S ∧ (∀ x ∈ S, f i (g x) = b ∧ c x (g x) = i) ∧
          #{x | f i x = a} + #{x | f i x = b} ≤ m + S.card) → False

lemma bounded (j k : ℕ) : BddAbove {n | Good j k n} := by
  refine ⟨j ^ k, ?_⟩
  rintro n ⟨c, -, -, h⟩
  choose f hf using h
  have hinj : Function.Injective (fun x : Fin n => fun i : Fin k => f i x) := by
    intro a b hab
    by_contra hne
    exact hf (c a b) a b hne rfl (congrFun hab (c a b))
  simpa using Fintype.card_le_of_injective _ hinj

lemma attains (j k : ℕ) : Good j k (F j k) := by
  apply Nat.sSup_mem _ (bounded j k)
  exact ⟨0, fun x => Fin.elim0 x, fun x => Fin.elim0 x, fun _ x => Fin.elim0 x,
    fun _ => ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩⟩

lemma delete {j k n : ℕ} (hk : 1 ≤ k) (c : Fin n → Fin n → Fin (k+1))
    (hs : ∀ x y, c x y = c y x)
    (ht : ∀ i x y z, x ≠ y → y ≠ z → x ≠ z →
      ¬ (c x y = i ∧ c y z = i ∧ c x z = i))
    (hf : ∀ i, ∃ f : Fin n → Fin j, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)
    (i : Fin (k+1)) (S : Finset (Fin n))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ i) :
    S.card ≤ F j k := by
  let e := S.equivFin.symm
  have hi : Function.Injective (fun x => (e x).val) :=
    Subtype.val_injective.comp e.injective
  have hp (t : Fin (k+1)) : ∃ l : Fin k, t ≠ i → i.succAbove l = t := by
    by_cases h : t = i
    · exact ⟨⟨0,hk⟩,fun hn => (hn h).elim⟩
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
    exact ⟨l,fun _ => hl⟩
  choose p hq using hp
  let d (x y : Fin S.card) := p (c (e x) (e y))
  have lift (x y : Fin S.card) (h : x ≠ y) (b : Fin k) (hb : d x y = b) :
      c (e x) (e y) = i.succAbove b := by
    rw [← hb]
    exact (hq _ (hS _ (e x).property _ (e y).property (hi.ne h))).symm
  apply le_csSup (bounded j k)
  refine ⟨d, fun x y => congrArg p (hs _ _), ?_, ?_⟩
  · rintro l x y z hxy hyz hxz ⟨ha,hb,hc⟩
    exact ht (i.succAbove l) _ _ _ (hi.ne hxy) (hi.ne hyz) (hi.ne hxz)
      ⟨lift x y hxy l ha, lift y z hyz l hb, lift x z hxz l hc⟩
  · intro l
    obtain ⟨f,hf'⟩ := hf (i.succAbove l)
    exact ⟨fun x => f (e x), fun x y h he => hf' _ _ (hi.ne h) (lift x y h l he)⟩

lemma drop_bound (j k : ℕ) (hk : 1 ≤ k) : F j (k+1) ≤ j * F j k := by
  obtain ⟨c,hs,ht,hf⟩ := attains j (k+1)
  let i : Fin (k+1) := 0
  obtain ⟨f,h⟩ := hf i
  have hb (a : Fin j) : #{x | f x = a} ≤ F j k := by
    apply delete hk c hs ht hf i
    intro x hx y hy hn he
    exact h x y hn he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hu := sum_le_sum (s := univ) (fun a _ => hb a)
  rw [sum_card_fiberwise_eq_card_filter] at hu
  simpa using hu

/-- A positive limiting density gives steps with small *relative* integer slack. -/
lemma flat_step (u : ℕ → ℝ) (hu : Antitone u) {L : ℝ} (hL : 0 < L)
    (hl : ∀ t, L ≤ u t) (ht : Tendsto u atTop (nhds L))
    (D : ℕ) (hD : 0 < D) (K : ℕ) :
    ∃ t : ℕ, K ≤ t ∧ (D : ℝ) * (t + 2 : ℝ) * (u t - u (t+1)) ≤ u (t+1) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨N,hN,hk,hn⟩ := ((ht.eventually (gt_mem_nhds
    (show L < L + L / (3 * D) by exact lt_add_of_pos_right _ (by positivity)))).and
    ((eventually_ge_atTop K).and (eventually_ge_atTop 1))).exists
  have hn' : (0 : ℝ) < N := by exact_mod_cast show 0 < N from hn
  have hh : (D : ℝ) * (3 * N) * (u N - u (N+N)) ≤ N * L := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < 3 * D by positivity)).mp
      (show u N - u (N+N) < L / (3 * D) by linarith [hl (N+N)])
    nlinarith [mul_lt_mul_of_pos_left h hn']
  have sum : ∑ r ∈ range N, (D : ℝ) * (3 * N) * (u (N+r) - u (N+r+1)) ≤
      ∑ _r ∈ range N, L := by
    have tele := sum_range_sub' (fun r => u (N+r)) N
    simp only [← Nat.add_assoc, Nat.add_zero] at tele
    rw [← mul_sum, tele, sum_const, card_range, nsmul_eq_mul]
    simpa using hh
  obtain ⟨r,hr,h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) sum
  have hlt := mem_range.mp hr
  refine ⟨N+r, by omega, le_trans ?_ (hl (N+r+1))⟩
  refine le_trans ?_ h
  have hnr : ((N+r : ℕ) : ℝ) + 2 ≤ 3 * (N : ℝ) := by exact_mod_cast (show N+r+2 ≤ 3*N by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr hd.le)
    (sub_nonneg.mpr (hu (Nat.le_succ _)))

lemma finite_obstruction (h₁ : H1) (h₂ : H2) :
    ∃ j : ℕ, 4 ≤ j ∧ ∀ D : ℕ, 1 ≤ D → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 1 ≤ k →
      j^(k+1) ≤ D * F j (k+1) → D*(k+1)*(j*F j k-F j (k+1)) ≤ F j (k+1) → False := by
  obtain ⟨j,hj,hj'⟩ := h₂
  refine ⟨j,hj,fun D hD => ?_⟩
  obtain ⟨K,hK⟩ := hj' D hD
  refine ⟨K,fun k hk hp hmass hgap => ?_⟩
  obtain ⟨c,hs,ht,hf⟩ := attains j (k+1)
  have cap := delete hp c hs ht hf
  choose f hf' using hf
  have fiber (i : Fin (k+1)) (a : Fin j) :
      ∀ x ∈ (univ.filter fun x => f i x = a), ∀ y ∈ (univ.filter fun x => f i x = a),
        x ≠ y → c x y ≠ i := by
    intro x hx y hy hn he
    exact hf' i x y hn he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine hK (k+1) (by omega) _ _ hmass (drop_bound j k hp) hgap c f hs ht hf'
    (fun i a => cap i _ (fiber i a)) ?_
  intro i a b hab
  have hdis : Disjoint (univ.filter fun x => f i x = a) (univ.filter fun x => f i x = b) := by
    exact disjoint_left.mpr fun _ ha hb => hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  obtain ⟨S,hS,g,hg,hg',hcard⟩ := h₁ _ _ (fun x y => c x y = i)
    (fun x y he => (hs y x).trans he) (cap i) _ _ hdis (fiber i a) (fiber i b)
  exact ⟨S,hS,g,hg,fun x hx => ⟨(mem_filter.mp (hg' x hx).1).2,(hg' x hx).2⟩,hcard⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_513849.main := by
  intro h₁ h₂
  obtain ⟨j,hj,obs⟩ := finite_obstruction h₁ h₂
  refine ⟨j,by omega,?_⟩
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  let u (t : ℕ) : ℝ := (F j (t+1) : ℝ) / (j : ℝ)^(t+1)
  have mono : Antitone u := by
    apply antitone_nat_of_succ_le
    intro t
    have h : (F j (t+1+1) : ℝ) ≤ (j : ℝ) * F j (t+1) := by
      exact_mod_cast drop_bound j (t+1) (by omega)
    dsimp only [u]
    rw [pow_succ (j : ℝ) (t+1), div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right h (show 0 ≤ (j : ℝ)^(t+1) by positivity) using 1
    ring
  let L := ⨅ t, u t
  have h0 : ∀ t, 0 ≤ u t := fun t => by dsimp [u]; positivity
  have hB : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨t,rfl⟩; exact h0 t⟩
  have ht : Tendsto u atTop (nhds L) := tendsto_atTop_ciInf mono hB
  have hl : ∀ t, L ≤ u t := ciInf_le hB
  have he : L = 0 := by
    by_contra hne
    have hL : 0 < L := lt_of_le_of_ne (le_ciInf h0) (Ne.symm hne)
    obtain ⟨d,hd⟩ := exists_nat_one_div_lt hL
    let D := d+1
    have hd' : 1 / (D : ℝ) < L := by simpa [D] using hd
    have hp : 1 ≤ D := by unfold D; omega
    obtain ⟨K,hK⟩ := obs D hp
    obtain ⟨t,ht',hflat⟩ := flat_step u mono hL hl ht D hp K
    apply hK (t+1) (by omega) (by omega)
    · have h := lt_of_lt_of_le hd' (hl (t+1))
      dsimp only [u] at h
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (D : ℝ)] at h
      exact_mod_cast h.le
    · have hcap := drop_bound j (t+1) (by omega)
      suffices h : (D : ℝ) * (↑(t+1+1 : ℕ) : ℝ) *
          ((j : ℝ) * F j (t+1) - F j (t+1+1)) ≤ (F j (t+1+1) : ℝ) by
        exact_mod_cast h
      dsimp only [u] at hflat
      rw [pow_succ (j : ℝ) (t+1)] at hflat
      field_simp at hflat
      push_cast
      nlinarith only [hflat]
  rw [he] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp ht

end OMA.R_mo_513849_R1
