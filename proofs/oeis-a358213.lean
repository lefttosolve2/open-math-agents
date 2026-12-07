import OMAStatements.S_oeis_a358213

namespace A
open OMA.S_oeis_a358213
noncomputable section

def p (i : ℕ) := Nat.nth Nat.Prime i
def P (k : ℕ) := OMA.S_oeis_a358213.primorial k
def M : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => M k n + if p k ∣ n then 0 else (p k - 1) * P k
def b (k : ℕ) := sInf {n | M k n < n}
def C (i n x : ℕ) := n.Coprime (expAux (x + 1) i x)

lemma pp i : Nat.Prime (p i) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
lemma p2 i : 2 ≤ p i := (pp i).two_le
lemma ps : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
lemma p0 : p 0 = 2 := Nat.nth_prime_zero_eq_two
lemma P0 : P 0 = 1 := by simp [P, OMA.S_oeis_a358213.primorial]
lemma Ps k : P (k + 1) = P k * p k := by simp [P, p, OMA.S_oeis_a358213.primorial, Finset.prod_range_succ]
lemma Pp k : 0 < P k := by induction k with | zero => simp [P0] | succ k ih => rw [Ps]; exact Nat.mul_pos ih (pp k).pos
lemma Pst : StrictMono P := strictMono_nat_of_lt_succ fun k => by rw [Ps]; simpa using Nat.mul_lt_mul_of_pos_left (pp k).one_lt (Pp k)
lemma Pd {i k} (h : i ≤ k) : P i ∣ P k := by
  induction k, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => rw [Ps]; exact dvd_mul_of_dvd_left ih _
lemma pP {i k} (h : i < k) : p i ∣ P k := dvd_trans ((Ps i).symm ▸ dvd_mul_left _ _) (Pd h)

lemma Ml k n : M k n < P k := by
  induction k with
  | zero => simp [M, P0]
  | succ k ih =>
    have := p2 k
    have : (p k - 1) * P k + P k = P k * p k := by zify [show 1 ≤ p k by omega]; ring
    rw [Ps, M]; split <;> omega

lemma Mm n : Monotone (M · n) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
lemma Mc {k m n} (h : ∀ i < k, p i ∣ m ↔ p i ∣ n) : M k m = M k n := by
  induction k with | zero => rfl | succ k ih => simp only [M, ih fun i hi => h i (by omega), h k (by omega)]
lemma Mmd k n : M k (n % P k) = M k n := Mc fun _ hi => Nat.dvd_mod_iff (pP hi)
lemma Mt {i k n} (hik : i ≤ k) (h : ∀ j, i ≤ j → j < k → p j ∣ n) : M k n = M i n := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [M, if_pos (h k hk (by omega)), Nat.add_zero]; exact ih fun j hj hjk => h j hj (by omega)

lemma bs k : M k (b k) < b k := Nat.sInf_mem (s := {n | M k n < n}) ⟨P k, Ml k _⟩
lemma bm {k n} (h : M k n < n) : b k ≤ n := Nat.sInf_le (s := {n | M k n < n}) h
lemma bP k : b k ≤ P k := bm (Ml k _)

lemma pnb k : ¬ p k ∣ b k := by
  classical rintro ⟨u, hu⟩
  have hu0 : 0 < u := by by_contra! h; have := bs k; simp [show u = 0 by omega] at hu; omega
  have hul : u < b k := hu ▸ by simpa using Nat.mul_lt_mul_of_pos_right (pp k).one_lt hu0
  have keep {i} (hi : i < k) (hd : p i ∣ b k) : p i ∣ u :=
    ((pp i).dvd_mul.1 (hu ▸ hd)).resolve_left fun he => (ps hi).ne ((Nat.prime_dvd_prime_iff_eq (pp i) (pp k)).1 he)
  let S := (Finset.range k).filter fun i => ¬ p i ∣ b k
  by_cases hs : S.Nonempty
  · let t := S.max' hs
    have ht := Finset.max'_mem S hs
    have htk : t < k := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    have hno : ¬ p t ∣ b k := (Finset.mem_filter.1 ht).2
    have haf j (hj : t < j) (hjk : j < k) : p j ∣ u := keep hjk (not_not.1 fun hn =>
      (not_le_of_gt hj) (Finset.le_max' S j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjk, hn⟩)))
    let d := (p k - 1) / p t * p t
    have hpt := p2 t; have hpq := ps htk; have hp0 := (pp t).pos
    have hd1 : d ≤ p k - 1 := Nat.div_mul_le_self _ _
    have hd2 : p t ≤ d := by simpa [d] using Nat.mul_le_mul_right (p t) (Nat.div_pos (show p t ≤ p k - 1 by omega) hp0)
    have hd3 : p k ≤ d + p t := by
      have := Nat.mod_add_div (p k - 1) (p t); have := Nat.mod_lt (p k - 1) hp0; dsimp [d]; rw [Nat.mul_comm ((p k - 1) / p t)]; omega
    have hmd : u * d < b k := by rw [hu, Nat.mul_comm (p k)]; exact Nat.mul_lt_mul_of_pos_left (by omega) hu0
    have hsize : P t ≤ u * d := by
      by_cases ht0 : t = 0
      · rw [ht0, P0]; exact Nat.mul_pos hu0 (by omega)
      · have h3 := p0 ▸ ps (show 0 < t by omega)
        have hgt := lt_of_le_of_lt ((show (p t - 1) * P t ≤ M (t + 1) (b k) by rw [M, if_neg hno]; omega).trans (Mm (b k) htk)) (bs k)
        have := Nat.mul_le_mul_right (P t) (show 2 ≤ p t - 1 by omega)
        have hup := Nat.mul_le_mul_right u (show p k ≤ 2 * d by omega)
        rw [← hu, Nat.mul_assoc, Nat.mul_comm d u] at hup; omega
    have htr : M k (u * d) = M t (u * d) := Mt htk.le fun j hj hjk =>
      hj.eq_or_lt.elim (fun e => e ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _) fun hj' => dvd_mul_of_dvd_left (haf j hj' hjk) _
    exact hmd.not_ge (bm (htr ▸ (Ml t _).trans_le hsize))
  · have htr : M k u = M 0 u := Mt (Nat.zero_le _) fun j _ hj =>
      keep hj (not_not.1 fun hn => hs ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hn⟩⟩)
    exact hul.not_ge (bm (by simpa [htr, M] using hu0))

lemma bst : StrictMono b := strictMono_nat_of_lt_succ fun k => by
  have hs := bs (k + 1)
  refine lt_of_le_of_ne (bm ((Mm _ (Nat.le_succ k)).trans_lt hs)) fun he => ?_
  rw [← he, M, if_neg (pnb k)] at hs
  have := p2 k; have := bP k; have := Nat.mul_le_mul_right (P k) (show 1 ≤ p k - 1 by omega); simp at this; omega

lemma b1 : b 1 = 2 := by
  have hu : b 1 ≤ P (0 + 1) := bP 1; rw [Ps, P0, p0] at hu
  have := bst (show 0 < 1 by decide); have := bs 0; omega

lemma bg {k} (hk : 2 ≤ k) : P (k - 1) ≤ P k - b k := by
  let n := P k / 2
  have he : 2 * n = P k := Nat.mul_div_cancel' (p0 ▸ pP (i := 0) (by omega))
  have h6 : 6 ≤ P k := by
    have h : P 2 ≤ P k := Pst.monotone hk
    simpa [Ps, P0, p0, show p 1 = 3 from Nat.nth_prime_one_eq_three] using h
  have htr : M k n = M 1 n := Mt (by omega) fun j hj hjk =>
    ((pp j).dvd_mul.1 (he.symm ▸ pP hjk)).resolve_left fun hd2 =>
      (p0 ▸ ps (show 0 < j by omega)).not_ge (Nat.le_of_dvd (by decide) hd2)
  have hM : M 1 n < P (0 + 1) := Ml 1 n; rw [Ps, P0, p0] at hM
  have hb := bm (show M k n < n by omega)
  have he' := Ps (k - 1); rw [show k - 1 + 1 = k by omega] at he'
  have := Nat.mul_le_mul_left (P (k - 1)) (p2 (k - 1)); omega

lemma e0 f i : expAux f i 0 = 1 := by induction f generalizing i with | zero => rfl | succ f ih => simp [expAux, ih]

lemma es x i u v (hu : x ≤ u) (hv : x ≤ v) : expAux u i x = expAux v i x := by
  induction x using Nat.strong_induction_on generalizing i u v with
  | h x ih =>
    by_cases hx : x = 0; · simp [hx, e0]
    cases u with | zero => omega | succ u =>
    cases v with | zero => omega | succ v =>
    simp only [expAux]; congr 1
    have ht : x / p i < x := Nat.div_lt_self (by omega) (p2 i)
    exact ih _ ht (i + 1) u v (by omega) (by omega)

lemma C0 i n : C i n 0 := by simp [C, e0]

lemma Cst i n x : C i n x ↔ (p i ∣ n → x % p i = 0) ∧ C (i + 1) n (x / p i) := by
  unfold C; rw [expAux]
  change n.Coprime (p i ^ (x % p i) * expAux x (i + 1) (x / p i)) ↔ _
  rw [es (x / p i) (i + 1) x (x / p i + 1) (Nat.div_le_self ..) (by omega), Nat.coprime_mul_iff_right]
  refine and_congr_left fun _ => ?_
  by_cases hz : x % p i = 0; · simp [hz]
  rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hz), Nat.coprime_comm, (pp i).coprime_iff_not_dvd]; tauto

lemma Ca i n h d (hd : d < p i) : C i n (p i * h + d) ↔ (p i ∣ n → d = 0) ∧ C (i + 1) n h := by
  rw [Cst]
  have hm : (p i * h + d) % p i = d := by simp [Nat.add_comm, Nat.mod_eq_of_lt hd]
  have he := Nat.div_add_mod (p i * h + d) (p i); rw [hm] at he
  rw [hm, Nat.eq_of_mul_eq_mul_left (pp i).pos (Nat.add_right_cancel he)]

lemma Cs i n d (hd : d < p i) : C i n d ↔ (p i ∣ n → d = 0) := by simpa [C0] using Ca i n 0 d hd

lemma Cb k n h s (hs : s < P k) : C 0 n (P k * h + s) ↔ C k n h ∧ C 0 n s := by
  induction k generalizing h s with
  | zero => rw [P0] at hs ⊢; simp [show s = 0 by omega, C0]
  | succ k ih =>
    rw [Ps] at hs ⊢
    have hr := Nat.mod_lt s (Pp k)
    have hd : s / P k < p k := (Nat.div_lt_iff_lt_mul (Pp k)).2 (by simpa [Nat.mul_comm] using hs)
    have he := Nat.div_add_mod s (P k)
    have he' : P k * p k * h + s = P k * (p k * h + s / P k) + s % P k := by rw [Nat.mul_add]; nlinarith
    rw [he', ih _ _ hr, Ca _ _ _ _ hd]
    have hsp := ih (s / P k) (s % P k) hr; rw [he, Cs _ _ _ hd] at hsp; rw [hsp]; tauto

lemma Cc k n x : C 0 n x ↔ C k n (x / P k) ∧ C 0 n (x % P k) := by
  simpa only [Nat.div_add_mod] using Cb k n (x / P k) (x % P k) (Nat.mod_lt _ (Pp k))

lemma Mok k n : C 0 n (M k n) := by
  induction k with
  | zero => exact C0 _ _
  | succ k ih =>
    change C 0 n (M k n + if p k ∣ n then 0 else (p k - 1) * P k)
    split_ifs with h
    · simpa using ih
    · rw [Nat.add_comm, Nat.mul_comm, Cb _ _ _ _ (Ml _ _)]
      exact ⟨(Cs _ _ _ (by have := p2 k; omega)).2 (by tauto), ih⟩

lemma Mmx {k n x} (hx : x < P k) (hc : C 0 n x) : x ≤ M k n := by
  induction k generalizing x with
  | zero => rw [P0] at hx; omega
  | succ k ih =>
    rw [Ps] at hx
    have hd : x / P k < p k := (Nat.div_lt_iff_lt_mul (Pp k)).2 (by simpa [mul_comm] using hx)
    obtain ⟨ht, hr⟩ := (Cc k n x).1 hc
    have hdv := (Cs _ _ _ hd).1 ht
    have hl := ih (Nat.mod_lt x (Pp k)) hr; have he := Nat.div_add_mod x (P k)
    change x ≤ M k n + if p k ∣ n then 0 else (p k - 1) * P k
    split_ifs with h
    · rw [hdv h, Nat.mul_zero] at he; omega
    · have := Nat.mul_le_mul_left (P k) (show x / P k ≤ p k - 1 by omega); nlinarith

lemma Pok {k n} (hn : ¬ p k ∣ n) : C 0 n (P k) := by
  simpa [C0] using (Cb k n 1 0 (Pp k)).2 ⟨(Cs k n 1 (p2 k)).2 (by tauto), C0 ..⟩

lemma Ll {n x} (hx : n ≤ x) (hc : C 0 n x) : A356309 n ≤ x :=
  Nat.sInf_le (show x ∈ {j | n ≤ j ∧ n.Coprime (A276086 j)} from ⟨hx, hc⟩)

lemma Ls n : n ≤ A356309 n ∧ C 0 n (A356309 n) :=
  Nat.sInf_mem (s := {j | n ≤ j ∧ n.Coprime (A276086 j)}) <| by
    by_cases hn : n = 0; · exact ⟨0, by omega, C0 0 n⟩
    have := Nat.add_two_le_nth_prime n
    exact ⟨P n, Pst.id_le n, Pok (Nat.not_dvd_of_pos_of_lt (by omega) (show n < p n by dsimp [p]; omega))⟩

lemma L1 : A356309 1 = 1 := le_antisymm (Ll le_rfl (Nat.coprime_one_left _)) (Ls 1).1

lemma jf {k n} (hm : M k n < n) : P k ≤ A356309 n := by
  by_contra! hs; have := Mmx hs (Ls n).2; have := (Ls n).1; omega

lemma Cm {i n h g} (hh : h < g) (he : h / p i = g / p i) (hc : C i n g) : C i n h ∧ C i n (h + 1) := by
  obtain ⟨hd, ht⟩ := (Cst i n g).1 hc
  have ha : ¬ p i ∣ n := fun hb => by
    have h1 := Nat.div_add_mod g (p i); have := Nat.div_add_mod h (p i); rw [hd hb, Nat.add_zero, ← he] at h1; omega
  have inn j (hj : h ≤ j) (hj' : j ≤ g) : C i n j :=
    (Cst i n j).2 ⟨by tauto, (le_antisymm (Nat.div_le_div_right hj') (he ▸ Nat.div_le_div_right hj)) ▸ ht⟩
  exact ⟨inn h le_rfl hh.le, inn (h + 1) (by omega) hh⟩

lemma jp {n} (hn : n < A356309 n) :
    ∃ t, 0 < n % P t ∧ M t n < n % P t ∧ A356309 n = P t * (n / P t + 1) ∧ A356302 n = P t - n % P t := by
  classical
  let y := A356309 n
  have hex : ∃ k, n / P k = y / P k := ⟨y + 1, by
    have hg : y < P (y + 1) := Pst.id_le (y + 1)
    rw [Nat.div_eq_of_lt (hn.trans hg), Nat.div_eq_of_lt hg]⟩
  obtain ⟨t, et⟩ : ∃ t, Nat.find hex = t + 1 := ⟨Nat.find hex - 1, by
    have : Nat.find hex ≠ 0 := fun h => by have he := Nat.find_spec hex; rw [h, P0, Nat.div_one, Nat.div_one] at he; omega
    omega⟩
  have hlt : n / P t < y / P t := lt_of_le_of_ne (Nat.div_le_div_right hn.le) (Nat.find_min hex (by omega))
  have he := Nat.find_spec hex; rw [et, Ps, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at he
  obtain ⟨ch, ch'⟩ := Cm hlt he ((Cc t n y).1 (Ls n).2).1
  have hM := Ml t n; have hnp := Nat.div_add_mod n (P t); have hyp := Nat.div_add_mod y (P t)
  have below : P t * (n / P t + 1) ≤ y := by have := Nat.mul_le_mul_left (P t) (show n / P t + 1 ≤ y / P t by omega); omega
  have hs : M t n < n % P t := by
    by_contra! ha
    have hL : y ≤ P t * (n / P t) + M t n := Ll (by omega) ((Cb t n (n / P t) (M t n) hM).2 ⟨ch, Mok t n⟩)
    rw [Nat.mul_add, Nat.mul_one] at below; omega
  have hr := Nat.mod_lt n (Pp t)
  have nextC : C 0 n (P t * (n / P t + 1)) := by simpa using (Cb t n (n / P t + 1) 0 (Pp t)).2 ⟨ch', C0 _ _⟩
  have hyEq : y = P t * (n / P t + 1) := le_antisymm (Ll (by rw [Nat.mul_add, Nat.mul_one]; omega) nextC) below
  exact ⟨t, by omega, hs, hyEq, by change y - n = _; rw [hyEq, Nat.mul_add, Nat.mul_one]; omega⟩

lemma Lb k : A356309 (b k) = P k := le_antisymm (Ll (bP k) (Pok (pnb k))) (jf (bs k))
lemma Le {k n} (hn : n < b k) : A356309 n < P k :=
  (Ll (by by_contra! h; exact hn.not_ge (bm h)) (Mok k n)).trans_lt (Ml k n)

lemma aeq k : a k = b k := by
  have hm : b k ∈ {n | A356309 n = OMA.S_oeis_a358213.primorial k} := Lb k
  have hs : A356309 (a k) = P k := Nat.sInf_mem (s := {n | A356309 n = OMA.S_oeis_a358213.primorial k}) ⟨_, hm⟩
  exact le_antisymm (Nat.sInf_le hm) (by by_contra! h; exact (Le h).ne hs)

lemma rb {k} (hk : 2 ≤ k) : IsRecord (b k) := by
  have hb := bs k; refine ⟨by omega, fun n hn he => ?_⟩
  have hl := Le he; have hg := bg hk
  change A356302 n < A356309 (b k) - b k; rw [Lb]
  by_cases hj : n < A356309 n
  · obtain ⟨t, _, _, hy, hd⟩ := jp hj
    have htk : t < k := Pst.lt_iff_lt.1 ((show P t ≤ A356309 n by rw [hy, Nat.mul_add, Nat.mul_one]; omega).trans_lt hl)
    have := Pst.monotone (show t ≤ k - 1 by omega); have := Nat.mod_lt n (Pp t); omega
  · change A356309 n - n < _; have := Pp (k - 1); omega

lemma rc {n} (hr : IsRecord n) : n = 1 ∨ ∃ t, 2 ≤ t ∧ n = b t := by
  have hn := hr.1
  by_cases h1 : n = 1; · exact .inl h1
  right
  have hd1 : A356309 1 - 1 < A356309 n - n := hr.2 1 (by omega) (by omega); rw [L1] at hd1
  obtain ⟨t, hs, hm, hy, hd⟩ := jp (n := n) (by omega)
  have hf := jf (by rwa [Mmd] : M t (n % P t) < n % P t)
  have he : n % P t = n := by
    have := Nat.mod_le n (P t); by_contra! hne
    have hrec : A356309 (n % P t) - n % P t < A356302 n := hr.2 _ hs (by omega); omega
  have hnp : n < P t := by have := Nat.mod_lt n (Pp t); omega
  rw [Nat.div_eq_of_lt hnp, Nat.zero_add, Nat.mul_one] at hy
  have hbt : n = b t := by
    have hb := bm (show M t n < n by omega); by_contra! hne
    have bp := bs t; have hh : A356309 (b t) - b t < A356309 n - n := hr.2 (b t) (by omega) (by omega)
    rw [Lb, hy] at hh; omega
  refine ⟨t, ?_, hbt⟩
  by_contra! h; interval_cases t
  · rw [P0] at hnp; omega
  · rw [b1] at hbt
    have : P 1 = 2 := by change P (0 + 1) = 2; rw [Ps, P0, p0, Nat.one_mul]
    omega

def r : ℕ → ℕ
  | 0 => 1
  | i + 1 => b (i + 2)

lemma rs : StrictMono r := strictMono_nat_of_lt_succ fun i => by
  cases i with
  | zero => have := bst (show 1 < 2 by decide); rw [b1] at this; change 1 < b 2; omega
  | succ i => exact bst (show i + 2 < i + 1 + 2 by omega)

lemma rr n : n ∈ Set.range r ↔ IsRecord n :=
  ⟨fun ⟨k, hk⟩ => hk ▸ match k with | 0 => ⟨le_rfl, fun j _ hj => by change j < 1 at hj; omega⟩ | i + 1 => rb (by omega),
   fun hr => (rc hr).elim (fun h => ⟨0, h.symm⟩) fun ⟨t, ht, hn⟩ => ⟨t - 2 + 1, by change b (t - 2 + 2) = n; rw [Nat.sub_add_cancel ht, hn]⟩⟩

lemma nr i : Nat.nth IsRecord i = r i := by
  classical
  have hinf : (Set.ofPred IsRecord).Infinite := by rw [show Set.ofPred IsRecord = Set.range r from (Set.ext rr).symm]; exact Set.infinite_range_of_injective rs.injective
  have ha j : ∀ hf : (Set.ofPred IsRecord).Finite, j < hf.toFinset.card := fun hf => (hinf hf).elim
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn r
    (fun x hx => let ⟨j, hj⟩ := (rr x).2 hx; ⟨j, ha j, hj⟩)
    (fun x _ => (rr _).1 ⟨x, rfl⟩) (fun _ _ _ _ h => rs h) (ha i)).symm

end
end A

theorem OMA.solution : type_of% @OMA.S_oeis_a358213.main := fun n hn => by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  rw [A.nr, A.aeq]; rfl
