import OMAStatements.S_mo_422868

open OMA.S_mo_422868

namespace M422868

lemma wt_rec n : wt n = n % 2 + wt (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [wt]
  · unfold wt; rw [Nat.digits_def' (by decide) hn]; simp

lemma wt_odd x : wt (2 * x + 1) = wt x + 1 := by
  rw [wt_rec, show (2 * x + 1) % 2 = 1 by omega, show (2 * x + 1) / 2 = x by omega, add_comm]

lemma wt_pow L : ∀ r < 2 ^ L, wt (2 ^ L + r) = wt r + 1 := by
  induction L with
  | zero => intro r hr; obtain rfl : r = 0 := by simpa using hr
            rw [wt_rec]; simp [wt]
  | succ L ih =>
    intro r hr; rw [pow_succ] at hr ⊢; rw [wt_rec, wt_rec r, show (2 ^ L * 2 + r) % 2 = r % 2 by omega,
      show (2 ^ L * 2 + r) / 2 = 2 ^ L + r / 2 by omega, ih (r / 2) (by omega)]; ring

lemma log_pow L r (hr : r < 2 ^ L) : Nat.log 2 (2 ^ L + r) = L :=
  Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

lemma size_half r (hr : 1 ≤ r) : Nat.size r = Nat.size (r / 2) + 1 := le_antisymm
  (Nat.size_le.2 (by rw [pow_succ]; have := Nat.lt_size_self (r / 2); omega))
  (Nat.succ_le_iff.2 <| Nat.lt_size.2 <| by
    rcases Nat.eq_zero_or_pos (r / 2) with h | h
    · rw [h]; simp; omega
    · have hs := Nat.size_pos.2 h; have h3 := Nat.lt_size.1 (show Nat.size (r / 2) - 1 < Nat.size (r / 2) by omega)
      rw [show 2 ^ Nat.size (r / 2) = 2 * 2 ^ (Nat.size (r / 2) - 1) by rw [← pow_succ']; congr 1; omega]; omega)

lemma wt_le_size : ∀ r, wt r ≤ Nat.size r
  | 0 => by simp [wt]
  | r + 1 => by rw [wt_rec, size_half (r + 1) (by omega)]; have := wt_le_size ((r + 1) / 2); omega

def g r := Nat.size r + wt r
lemma g_zero : g 0 = 0 := by simp [g, wt]
lemma g_half r (hr : 1 ≤ r) : g r = g (r / 2) + 1 + r % 2 := by unfold g; rw [size_half r hr, wt_rec r]; ring
lemma g_even x (hx : 1 ≤ x) : g (2 * x) = g x + 1 := by rw [g_half (2 * x) (by omega), show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega]
lemma g_odd x : g (2 * x + 1) = g x + 2 := by rw [g_half (2 * x + 1) (by omega), show (2 * x + 1) % 2 = 1 by omega, show (2 * x + 1) / 2 = x by omega]
lemma g_one : g 1 = 2 := by simpa [g_zero] using g_odd 0

lemma g_pos x (hx : 1 ≤ x) : 2 ≤ g x := by
  have := Nat.size_pos.2 hx
  have h1 := Nat.pow_log_le_self 2 (by omega : x ≠ 0); have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have : 1 ≤ wt x := by rw [show x = 2 ^ Nat.log 2 x + (x - 2 ^ Nat.log 2 x) by omega, wt_pow _ _ (by rw [pow_succ] at h2; omega)]; omega
  unfold g; omega

lemma g_succ_le : ∀ s, 1 ≤ s → g (s + 1) ≤ g s + 1 := fun s => by
  induction s using Nat.strong_induction_on with | _ s ih =>
  intro hs; obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [g_odd, g_even x (by omega)]
  · rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, g_even (x + 1) (by omega), g_odd]
    rcases Nat.eq_zero_or_pos x with rfl | hx; · rw [g_one, g_zero]
    · have := ih x (by omega) hx; omega

lemma g_pow_sub_one n : g (2 ^ n - 1) = 2 * n := by
  induction n with | zero => simp [g_zero] | succ n ih =>
    have := Nat.one_le_two_pow (n := n)
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ]; omega, g_odd, ih]; ring

lemma T_pow L r j (hj : j < L) : T (2 ^ L + r) j = T r j := by
  unfold T; rw [show 2 ^ L = 2 ^ j * (2 * 2 ^ (L - j - 1)) by rw [← pow_succ', ← pow_add]; congr 1; omega, Nat.mul_add_div (by positivity)]; omega

lemma b_eq L r (hr : r < 2 ^ L) : b (2 ^ L + r) = sInf {m | 1 ≤ m ∧ T (2 ^ L + r) (L + m - 1 - wt r) = 1} := by
  have hw := (wt_le_size r).trans (Nat.size_le.2 hr)
  have hl : ell (2 * (2 ^ L + r) + 1) = L + 1 := by
    rw [ell, show 2 * (2 ^ L + r) + 1 = 2 ^ (L + 1) + (2 * r + 1) by rw [pow_succ]; ring]; exact log_pow _ _ (by rw [pow_succ]; omega)
  have hwt : wt (2 * (2 ^ L + r) + 1) = wt r + 2 := by rw [wt_odd, wt_pow L r hr]
  have hTo n j : T (2 * n + 1) (j + 1) = T n j := by unfold T; rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * n + 1) / 2 = n by omega]
  unfold b a; rw [hl, hwt]; congr 1; ext m; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hm => by rw [show L + 1 + m + 1 - (wt r + 2) = L + m - 1 - wt r + 1 by omega, hTo]

lemma cA L r (hr : r < 2 ^ L) (h : g r ≤ L) : c (2 ^ L + r) = 0 := by
  have hw := (wt_le_size r).trans (Nat.size_le.2 hr); have hsz : r < 2 ^ (L - wt r) := Nat.size_le.1 (by unfold g at h; omega)
  have hmem : wt r + 1 ∈ {m | 1 ≤ m ∧ T (2 ^ L + r) (L + m - 1 - wt r) = 1} :=
    ⟨by omega, by rw [show L + (wt r + 1) - 1 - wt r = L by omega, T, add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hr]⟩
  have hinf : sInf {m | 1 ≤ m ∧ T (2 ^ L + r) (L + m - 1 - wt r) = 1} = wt r + 1 :=
    le_antisymm (Nat.sInf_le hmem) <| le_csInf ⟨_, hmem⟩ fun m ⟨hm, hT⟩ => by_contra fun hlt => by
      rw [T_pow L r _ (by omega), T, Nat.div_eq_of_lt (hsz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at hT; simp at hT
  unfold c; rw [b_eq L r hr, hinf, wt_pow L r hr]; push_cast; ring

lemma cB L r (hr : r < 2 ^ L) (h : L < g r) : 0 < c (2 ^ L + r) := by
  have hw := (wt_le_size r).trans (Nat.size_le.2 hr); have hr0 : r ≠ 0 := by rintro rfl; rw [g_zero] at h; omega
  have hj1 : L - wt r ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by decide) (by_contra fun hlt => by have := Nat.size_le.2 (not_le.1 hlt); unfold g at h; omega)
  have hj2 : Nat.log 2 r < L := Nat.log_lt_of_lt_pow hr0 hr
  have hTlog : T r (Nat.log 2 r) = 1 := by
    have := Nat.pow_log_le_self 2 hr0; have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r; rw [pow_succ] at h2
    unfold T; rw [Nat.div_eq_of_lt_le (show 1 * 2 ^ Nat.log 2 r ≤ r by omega) (show r < (1 + 1) * 2 ^ Nat.log 2 r by omega)]
  have hsz : r.size ≤ Nat.log 2 r + 1 := Nat.size_le.2 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r)
  have hle : sInf {m | 1 ≤ m ∧ T (2 ^ L + r) (L + m - 1 - wt r) = 1} ≤ Nat.log 2 r + 1 + wt r - L := Nat.sInf_le
    ⟨by unfold g at h; omega, by rw [show L + (Nat.log 2 r + 1 + wt r - L) - 1 - wt r = Nat.log 2 r by unfold g at h; omega, T_pow L r _ hj2, hTlog]⟩
  unfold c; rw [b_eq L r hr, wt_pow L r hr]; push_cast; unfold g at h; omega

lemma isD_iff L r (hr : r < 2 ^ L) (hk : 2 ≤ 2 ^ L + r) :
    IsD (2 ^ L + r) ↔ (L = 1 ∧ r = 1) ∨ ∃ s, 1 ≤ s ∧ r = 4 * s + 3 ∧ L = g s + 3 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · exact ⟨fun ⟨_, h, _, _⟩ => by have := cA L 0 hr (by rw [g_zero]; omega); omega, fun h => by rcases h with ⟨_, h⟩ | ⟨_, _, h, _⟩ <;> omega⟩
  have arith : (L < g r ∧ g (r - 1) ≤ L ∧ (r + 1 < 2 ^ L → g (r + 1) ≤ L)) ↔
      (L = 1 ∧ r = 1) ∨ ∃ s, 1 ≤ s ∧ r = 4 * s + 3 ∧ L = g s + 3 := ⟨fun ⟨ha, hb, hc⟩ => by
    obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' r
    · by_cases h2 : 2 * x + 1 < 2 ^ L
      · have := hc h2; rw [g_odd] at this; rw [g_even x (by omega)] at ha; omega
      · have hL : L ≠ 0 := by rintro rfl; simp at hr; omega
        have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
        omega
    · rw [show 2 * x + 1 - 1 = 2 * x by omega] at hb; rw [g_odd] at ha
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · left; rw [g_zero] at ha; have : L ≠ 0 := by rintro rfl; simp at hr
        exact ⟨by omega, rfl⟩
      · rw [g_even x hx] at hb
        by_cases h2 : 2 * x + 1 + 1 < 2 ^ L
        · have hc' := hc h2; obtain ⟨y, rfl | rfl⟩ := Nat.even_or_odd' x
          · rw [show 2 * (2 * y) + 1 + 1 = 2 * (2 * y + 1) by ring, g_even _ (by omega), g_odd] at hc'
            rw [g_even y (by omega)] at hb ha; omega
          · rw [show 2 * (2 * y + 1) + 1 + 1 = 2 * (2 * (y + 1)) by ring, g_even _ (by omega), g_even _ (by omega)] at hc'
            rw [g_odd] at hb ha; rcases Nat.eq_zero_or_pos y with rfl | hy
            · rw [g_one] at hc'; rw [g_zero] at hb ha; omega
            · exact .inr ⟨y, hy, by ring, by omega⟩
        · have h3 := g_pow_sub_one L; rw [← show 2 * x + 1 = 2 ^ L - 1 by omega, g_odd] at h3; have := g_pos x hx; omega,
    fun h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩
      · exact ⟨by rw [g_one]; norm_num, by simp [g_zero], fun h => by norm_num at h⟩
      · refine ⟨by rw [show 4 * s + 3 = 2 * (2 * s + 1) + 1 by ring, g_odd, g_odd]; omega,
          by rw [show 4 * s + 3 - 1 = 2 * (2 * s + 1) by omega, g_even _ (by omega), g_odd], fun _ => by
          rw [show 4 * s + 3 + 1 = 2 * (2 * (s + 1)) by ring, g_even _ (by omega), g_even _ (by omega)]; have := g_succ_le s hs; omega⟩⟩
  rw [← arith, IsD, show 2 ^ L + r - 1 = 2 ^ L + (r - 1) by omega, show 2 ^ L + r + 1 = 2 ^ L + (r + 1) by ring]
  refine ⟨fun ⟨_, h1, h2, h3⟩ => ⟨by_contra fun h => by have := cA L r hr (not_lt.1 h); omega,
      by_contra fun h => by have := cB L (r - 1) (by omega) (not_le.1 h); omega,
      fun hr2 => by_contra fun h => by have := cB L (r + 1) hr2 (not_le.1 h); omega⟩,
    fun ⟨h1, h2, h3⟩ => ⟨hk, cB L r hr h1, cA L (r - 1) (by omega) h2,
      if hr2 : r + 1 < 2 ^ L then cA L (r + 1) hr2 (h3 hr2)
      else (show 2 ^ L + (r + 1) = 2 ^ (L + 1) + 0 by rw [pow_succ]; omega) ▸ cA (L + 1) 0 (by positivity) (by rw [g_zero]; omega)⟩⟩

def phi s := 2 ^ (g s + 3) + 4 * s + 3
lemma phi_lt s : 4 * s + 3 < 2 ^ (g s + 3) := by
  have := (Nat.lt_size_self s).trans_le (Nat.pow_le_pow_right (by decide) (show s.size ≤ g s by unfold g; omega))
  rw [pow_add]; norm_num; omega
lemma log_phi s : Nat.log 2 (phi s) = g s + 3 := by rw [phi, add_assoc]; exact log_pow _ _ (phi_lt s)
lemma phi_inj : Function.Injective phi := fun s t h => by
  have h1 := log_phi s; rw [h, log_phi t] at h1; unfold phi at h
  have hg : g s = g t := by omega
  rw [hg] at h; omega
lemma phi_gt s : 8 ≤ phi s := by have : 2 ^ 3 ≤ 2 ^ (g s + 3) := Nat.pow_le_pow_right (by decide) (by omega); unfold phi; norm_num at this; omega

lemma isD_char k : IsD k ↔ k = 3 ∨ ∃ s, 1 ≤ s ∧ k = phi s := by
  refine ⟨fun hk => ?_, fun h => ?_⟩
  · have h2 := hk.1; have h1 := Nat.pow_log_le_self 2 (by omega : k ≠ 0); have h3 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k; rw [pow_succ] at h3
    have hkr : k = 2 ^ Nat.log 2 k + (k - 2 ^ Nat.log 2 k) := by omega
    rcases (isD_iff (Nat.log 2 k) (k - 2 ^ Nat.log 2 k) (by omega) (by omega)).1 (hkr ▸ hk) with ⟨hL, hr⟩ | ⟨s, hs, hr, hL⟩
    · left; rw [hL, pow_one] at hr; omega
    · right; exact ⟨s, hs, by unfold phi; rw [hL] at hr h1; omega⟩
  · rcases h with rfl | ⟨s, hs, rfl⟩
    · simpa using (isD_iff 1 1 (by decide) (by decide)).2 (.inl ⟨rfl, rfl⟩)
    · simpa [phi, add_assoc] using (isD_iff (g s + 3) (4 * s + 3) (phi_lt s) (by have := phi_lt s; omega)).2 (.inr ⟨s, hs, rfl, rfl⟩)

lemma isD_inf : (Set.ofPred IsD).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun s => phi (s + 1)) (fun _ _ h => by have := phi_inj h; omega) fun s => (isD_char _).2 (.inr ⟨s + 1, by omega, rfl⟩)
lemma isD_three : IsD 3 := (isD_char 3).2 (.inl rfl)
lemma nth_zero_eq : Nat.nth IsD 0 = 3 := by
  rw [Nat.nth_zero]; exact le_antisymm (Nat.sInf_le isD_three) (le_csInf ⟨3, isD_three⟩ fun k hk =>
    (isD_char k).1 hk |>.elim (· ▸ le_rfl) fun ⟨s, _, e⟩ => by have := phi_gt s; omega)

lemma d_spec n (hn : 2 ≤ n) : ∃ s, 1 ≤ s ∧ d n = phi s :=
  ((isD_char _).1 (Nat.nth_mem_of_infinite isD_inf (n - 1))).resolve_left fun h => by
    have := Nat.nth_injective isD_inf (h.trans nth_zero_eq.symm); omega

lemma f_of n s (hn : 2 ≤ n) (h : d n = phi s) : f n = s + 1 ∧ d n - 2 ^ e n + 1 = 4 * (s + 1) := by
  have h2 : d n - 2 ^ e n + 1 = 4 * (s + 1) := by rw [e, ell, h, log_phi, phi]; omega
  exact ⟨by unfold f; rw [if_neg (by omega), h2]; omega, h2⟩

lemma cnt : ∀ N, {s | 1 ≤ s ∧ g s = N}.encard = (Nat.fib (N - 1) : ℕ∞)
  | 0 => by rw [show {s | 1 ≤ s ∧ g s = 0} = ∅ from Set.ext fun s => by simp; intro hs; have := g_pos s hs; omega]; simp
  | 1 => by rw [show {s | 1 ≤ s ∧ g s = 1} = ∅ from Set.ext fun s => by simp; intro hs; have := g_pos s hs; omega]; simp
  | 2 => by
      rw [show {s | 1 ≤ s ∧ g s = 2} = {1} from Set.ext fun s => ⟨fun ⟨hs, hg⟩ => by
        rw [Set.mem_singleton_iff]; by_contra h
        rw [g_half s (by omega)] at hg; have := g_pos (s / 2) (by omega); omega,
        fun h => by rw [Set.mem_singleton_iff] at h; subst h; exact ⟨le_rfl, g_one⟩⟩]; simp
  | N + 3 => by
      have hrec : {s | 1 ≤ s ∧ g s = N + 3} = (2 * ·) '' {s | 1 ≤ s ∧ g s = N + 2} ∪ (2 * · + 1) '' {s | 1 ≤ s ∧ g s = N + 1} :=
        Set.ext fun s => ⟨fun ⟨hs, hg⟩ => by
          obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' s
          · left; exact ⟨x, ⟨by omega, by rw [g_even x (by omega)] at hg; omega⟩, rfl⟩
          · right; rw [g_odd] at hg; have : x ≠ 0 := by rintro rfl; rw [g_zero] at hg; omega
            exact ⟨x, ⟨by omega, by omega⟩, rfl⟩,
          fun h => h.elim (by rintro ⟨x, ⟨hx, hg⟩, rfl⟩; exact ⟨by dsimp; omega, by dsimp; rw [g_even x hx, hg]⟩)
            (by rintro ⟨x, ⟨hx, hg⟩, rfl⟩; exact ⟨by dsimp; omega, by dsimp; rw [g_odd, hg]⟩)⟩
      have hdisj : Disjoint ((2 * ·) '' {s | 1 ≤ s ∧ g s = N + 2}) ((2 * · + 1) '' {s | 1 ≤ s ∧ g s = N + 1}) :=
        Set.disjoint_left.2 fun _ ⟨_, _, e1⟩ ⟨_, _, e2⟩ => by dsimp at e1 e2; omega
      rw [hrec, Set.encard_union_eq hdisj,
        (show Function.Injective (2 * ·) from fun _ _ h => by dsimp at h; omega).encard_image,
        (show Function.Injective (2 * · + 1) from fun _ _ h => by dsimp at h; omega).encard_image, cnt (N + 2), cnt (N + 1)]
      show (Nat.fib (N + 1) : ℕ∞) + Nat.fib N = Nat.fib (N + 2); rw [Nat.fib_add_two]; push_cast; ring

end M422868

open M422868 in
theorem OMA.solution : type_of% @OMA.S_mo_422868.main := by
  refine ⟨fun L => ?_, fun n hn => let ⟨s, _, h⟩ := d_spec n hn; (f_of n s hn h).2 ▸ ⟨_, rfl⟩, ⟨?_, ?_, ?_⟩⟩
  · have himg : d '' {n | 1 ≤ n ∧ e n = L} = {k | IsD k ∧ Nat.log 2 k = L} := Set.ext fun k =>
      ⟨fun ⟨_, ⟨_, he⟩, h⟩ => h ▸ ⟨Nat.nth_mem_of_infinite isD_inf _, he⟩, fun ⟨hk, hL⟩ =>
        let ⟨i, hi⟩ := (Nat.range_nth_of_infinite isD_inf ▸ hk : k ∈ Set.range (Nat.nth IsD))
        ⟨i + 1, ⟨by omega, by simpa [e, ell, d, hi] using hL⟩, by simpa [d] using hi⟩⟩
    have hinj : Set.InjOn d {n | 1 ≤ n ∧ e n = L} := fun n hn m hm h => by have := Nat.nth_injective isD_inf h; have := hn.1; have := hm.1; omega
    have hlog3 : Nat.log 2 3 = 1 := by simpa using log_pow 1 1 (by decide)
    rw [← hinj.encard_image, himg]; split_ifs with hL
    · subst hL; rw [show {k | IsD k ∧ Nat.log 2 k = 1} = {3} from Set.ext fun k =>
        ⟨fun ⟨hk, h1⟩ => (isD_char k).1 hk |>.elim id fun ⟨s, _, e⟩ => by rw [e, log_phi] at h1; omega, fun h => h ▸ ⟨isD_three, hlog3⟩⟩]; simp
    · rw [show {k | IsD k ∧ Nat.log 2 k = L} = phi '' {s | 1 ≤ s ∧ g s = L - 3} from Set.ext fun k =>
        ⟨fun ⟨hk, hk2⟩ => (isD_char k).1 hk |>.elim (fun h => absurd (hk2.symm.trans (h ▸ hlog3)) hL)
          fun ⟨s, hs, e⟩ => ⟨s, ⟨hs, by rw [e, log_phi] at hk2; omega⟩, e.symm⟩,
         fun ⟨s, ⟨hs, hg⟩, e⟩ => e ▸ ⟨(isD_char _).2 (.inr ⟨s, hs, rfl⟩), by rw [log_phi]; have := g_pos s hs; omega⟩⟩,
        phi_inj.encard_image, cnt, show L - 3 - 1 = L - 4 by omega]
  · intro n hn; simp only [Set.mem_ofPred_eq] at hn; rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2; · simp [f]
    · obtain ⟨s, _, h⟩ := d_spec n h2; rw [Set.mem_ofPred_eq, (f_of n s h2 h).1]; omega
  · intro n hn m hm hnm; simp only [Set.mem_ofPred_eq] at hn hm
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2 <;> rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h3
    · rfl
    · obtain ⟨s, _, h⟩ := d_spec m h3; rw [(f_of m s h3 h).1] at hnm; simp [f] at hnm; omega
    · obtain ⟨s, _, h⟩ := d_spec n h2; rw [(f_of n s h2 h).1] at hnm; simp [f] at hnm; omega
    · obtain ⟨s, _, h⟩ := d_spec n h2; obtain ⟨t, _, h'⟩ := d_spec m h3
      rw [(f_of n s h2 h).1, (f_of m t h3 h').1] at hnm
      have := Nat.nth_injective isD_inf (h.trans (show s = t by omega ▸ h'.symm)); omega
  · intro t ht; simp only [Set.mem_ofPred_eq] at ht; rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | h2; · exact ⟨1, by simp, by simp [f]⟩
    · obtain ⟨i, hi⟩ : phi (t - 1) ∈ Set.range (Nat.nth IsD) := Nat.range_nth_of_infinite isD_inf ▸ (isD_char _).2 (.inr ⟨t - 1, by omega, rfl⟩)
      have hi0 : i ≠ 0 := by rintro rfl; rw [nth_zero_eq] at hi; have := phi_gt (t - 1); omega
      exact ⟨i + 1, by simp, by rw [(f_of (i + 1) (t - 1) (by omega) (by simpa [d] using hi)).1]; omega⟩
