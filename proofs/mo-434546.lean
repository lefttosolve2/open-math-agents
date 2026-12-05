import OMAStatements.S_mo_434546
import Mathlib

/-!
General fact: if the player moving at the times in `P` has no strategy forcing `B`, then for every
countable family of strategies of that player, the other player has one strategy defeating all of
them. Positions are good when the `P`-player cannot force `B` from them; from a good position and
any strategy one finds a play avoiding `B` through good positions. Enumerate the family, build plays
`y n` defeating `f n` that agree at the opponent's moves whenever their positions agree (choosing at
each stage the branch after the latest first deviation), and let the opponent copy them.
-/

open OMA.S_mo_434546 in
theorem OMA.solution : type_of% @OMA.S_mo_434546.main := by
  classical
  have hlen : ∀ (x : ℕ → ℕ) n, (pos x n).length = n := by
    intro x n
    simp [pos]
  have hsucc : ∀ (x : ℕ → ℕ) n, pos x (n + 1) = pos x n ++ [x n] := by
    intro x n
    exact List.ofFn_succ_last
  have hposeq : ∀ (x y : ℕ → ℕ) k, pos x k = pos y k ↔ ∀ i < k, x i = y i := by
    intro x y k
    constructor
    · intro h i hi
      exact congrArg (fun f => f ⟨i, hi⟩) (List.ofFn_injective h)
    · intro h
      exact congrArg List.ofFn (funext fun i : Fin k => h i i.2)
  have htake : ∀ (x : ℕ → ℕ) n k, k ≤ n → (pos x n).take k = pos x k := by
    intro x n k hk
    apply List.ext_getElem
    · rw [List.length_take, hlen, hlen]
      omega
    · intro i h1 h2
      simp [pos]
  have hleast : ∀ Q : ℕ → Prop, (∃ n, Q n) → Q (sInf {n | Q n}) ∧ ∀ m, Q m → sInf {n | Q n} ≤ m :=
    fun Q h => ⟨Nat.sInf_mem (s := {n | Q n}) h, fun m hm => Nat.sInf_le (s := {n | Q n}) hm⟩
  have gen : ∀ (P : ℕ → Prop) (B : Set (ℕ → ℕ)),
      (¬ ∃ σ : List ℕ → ℕ, ∀ x, (∀ n, P n → x n = σ (pos x n)) → x ∈ B) →
      ∀ S : Set (List ℕ → ℕ), S.Countable → ∃ τ : List ℕ → ℕ, ∀ σ ∈ S, ∀ x,
        (∀ n, P n → x n = σ (pos x n)) → (∀ n, ¬ P n → x n = τ (pos x n)) → x ∉ B := by
    intro P B hno
    obtain ⟨Win, hWin⟩ : ∃ Win : List ℕ → Prop, ∀ p, Win p ↔ ∃ σ : List ℕ → ℕ, ∀ x,
        pos x p.length = p → (∀ n, p.length ≤ n → P n → x n = σ (pos x n)) → x ∈ B :=
      ⟨_, fun _ => Iff.rfl⟩
    have G0 : ¬ Win [] := by
      rw [hWin]
      rintro ⟨σ, hσ⟩
      exact hno ⟨σ, fun x hx => hσ x (by simp [pos]) (fun n _ hn => hx n hn)⟩
    have G1 : ∀ p a, ¬ Win p → P p.length → ¬ Win (p ++ [a]) := by
      intro p a hp hP hw
      rw [hWin] at hw
      obtain ⟨σ', hσ'⟩ := hw
      apply hp
      rw [hWin]
      refine ⟨fun q => if q = p then a else σ' q, fun x hx hf => ?_⟩
      have hxa : x p.length = a := by
        simpa [hx] using hf p.length le_rfl hP
      apply hσ' x
      · rw [List.length_append, List.length_singleton, hsucc, hx, hxa]
      · intro n hn hPn
        rw [List.length_append, List.length_singleton] at hn
        have h1 := hf n (by omega) hPn
        have h2 : pos x n ≠ p := fun h => by
          have := congrArg List.length h
          rw [hlen] at this
          omega
        simpa [h2] using h1
    have K : ∀ (σ : List ℕ → ℕ) (p : List ℕ), ¬ Win p → ∃ y, pos y p.length = p ∧
        (∀ n, p.length ≤ n → P n → y n = σ (pos y n)) ∧
        (∀ n, p.length ≤ n → ¬ Win (pos y n)) ∧ y ∉ B := by
      intro σ p hp
      by_contra hcon
      have hW0 : ∀ r, ∃ w : List ℕ → ℕ, Win r → ∀ x, pos x r.length = r →
          (∀ n, r.length ≤ n → P n → x n = w (pos x n)) → x ∈ B := by
        intro r
        by_cases hr : Win r
        · obtain ⟨w, hw⟩ := (hWin r).1 hr
          exact ⟨w, fun _ => hw⟩
        · exact ⟨fun _ => 0, fun h => absurd h hr⟩
      choose W hW using hW0
      obtain ⟨σs, hσs⟩ : ∃ σs : List ℕ → ℕ, ∀ q, σs q =
          if ∃ k, p.length ≤ k ∧ k ≤ q.length ∧ Win (q.take k) then
            W (q.take (sInf {k | p.length ≤ k ∧ k ≤ q.length ∧ Win (q.take k)})) q else σ q :=
        ⟨_, fun _ => rfl⟩
      apply hp
      rw [hWin]
      refine ⟨σs, fun x hx hfx => ?_⟩
      by_cases hex : ∃ n, p.length ≤ n ∧ Win (pos x n)
      · obtain ⟨n0, hn0, hmin⟩ : ∃ n0, (p.length ≤ n0 ∧ Win (pos x n0)) ∧
            ∀ k, p.length ≤ k → Win (pos x k) → n0 ≤ k :=
          ⟨Nat.find hex, Nat.find_spec hex, fun k h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
        apply hW (pos x n0) hn0.2 x (by rw [hlen])
        intro n hn hPn
        rw [hlen] at hn
        rw [hfx n (by omega) hPn, hσs]
        have hex2 : ∃ k, p.length ≤ k ∧ k ≤ (pos x n).length ∧ Win ((pos x n).take k) :=
          ⟨n0, hn0.1, by rw [hlen]; exact hn, by rw [htake x n n0 hn]; exact hn0.2⟩
        rw [if_pos hex2]
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hleast
          (fun k => p.length ≤ k ∧ k ≤ (pos x n).length ∧ Win ((pos x n).take k)) hex2
        have h5 := h4 n0 ⟨hn0.1, by rw [hlen]; exact hn, by rw [htake x n n0 hn]; exact hn0.2⟩
        have h2' := h2.trans (hlen x n).le
        rw [htake x n _ h2'] at h3
        have h6 := hmin _ h1 h3
        have h7 : sInf {k | p.length ≤ k ∧ k ≤ (pos x n).length ∧ Win ((pos x n).take k)} = n0 :=
          le_antisymm h5 h6
        rw [h7, htake x n n0 hn]
      · have hng : ∀ n, p.length ≤ n → ¬ Win (pos x n) := fun n h1 h2 => hex ⟨n, h1, h2⟩
        by_contra hxB
        apply hcon
        refine ⟨x, hx, fun n hn hPn => ?_, hng, hxB⟩
        rw [hfx n hn hPn, hσs, if_neg]
        rintro ⟨k, h1, h2, h3⟩
        rw [hlen] at h2
        rw [htake x n k h2] at h3
        exact hng k h1 h3
    obtain ⟨Coh, hCoh⟩ : ∃ Coh : (ℕ → ℕ) → (ℕ → ℕ) → Prop, ∀ y z,
        Coh y z ↔ ∀ k, ¬ P k → pos y k = pos z k → y k = z k := ⟨_, fun _ _ => Iff.rfl⟩
    have cohrefl : ∀ y, Coh y y := fun y => (hCoh y y).2 fun _ _ _ => rfl
    have cohsymm : ∀ y z, Coh y z → Coh z y := fun y z h =>
      (hCoh z y).2 fun k hk hp => ((hCoh y z).1 h k hk hp.symm).symm
    obtain ⟨Inv, hInv⟩ : ∃ Inv : List (ℕ → ℕ) → Prop, ∀ l, Inv l ↔
        (∀ z ∈ l, (∀ n, ¬ Win (pos z n)) ∧ z ∉ B) ∧ ∀ z ∈ l, ∀ z' ∈ l, Coh z z' :=
      ⟨_, fun _ => Iff.rfl⟩
    have Step : ∀ (l : List (ℕ → ℕ)) (σ : List ℕ → ℕ), ∃ y : ℕ → ℕ, Inv l →
        (∀ n, P n → y n = σ (pos y n)) ∧ y ∉ B ∧ (∀ n, ¬ Win (pos y n)) ∧ ∀ z ∈ l, Coh y z := by
      intro l σ
      by_cases hI : Inv l
      swap
      · exact ⟨fun _ => 0, fun h => absurd h hI⟩
      rw [hInv] at hI
      obtain ⟨hI1, hI2⟩ := hI
      by_cases h1 : ∃ z ∈ l, ∀ n, P n → z n = σ (pos z n)
      · obtain ⟨z, hz, hzf⟩ := h1
        exact ⟨z, fun _ => ⟨hzf, (hI1 z hz).2, (hI1 z hz).1, fun z' hz' => hI2 z hz z' hz'⟩⟩
      by_cases h2 : l = []
      · subst h2
        obtain ⟨y, -, hy1, hy2, hy3⟩ := K σ [] G0
        exact ⟨y, fun _ => ⟨fun n hn => hy1 n (Nat.zero_le _) hn, hy3,
          fun n => hy2 n (Nat.zero_le _), by simp⟩⟩
      have hv : ∀ z ∈ l, ∃ i, P i ∧ z i ≠ σ (pos z i) := by
        intro z hz
        by_contra hc
        exact h1 ⟨z, hz, fun n hn => Classical.byContradiction fun hne => hc ⟨n, hn, hne⟩⟩
      obtain ⟨v, hv'⟩ : ∃ v : (ℕ → ℕ) → ℕ, ∀ z, v z = sInf {i | P i ∧ z i ≠ σ (pos z i)} :=
        ⟨_, fun _ => rfl⟩
      have hvmem : ∀ z ∈ l, P (v z) ∧ z (v z) ≠ σ (pos z (v z)) := by
        intro z hz
        rw [hv']
        exact (hleast _ (hv z hz)).1
      have hvmin : ∀ z i, P i → z i ≠ σ (pos z i) → v z ≤ i := by
        intro z i hi hne
        rw [hv']
        exact Nat.sInf_le ⟨hi, hne⟩
      obtain ⟨zs, hzs, hmax⟩ : ∃ zs ∈ l, ∀ z ∈ l, v z ≤ v zs := by
        obtain ⟨zs, hzs, hm⟩ := l.toFinset.exists_max_image v ((List.toFinset_nonempty_iff l).2 h2)
        exact ⟨zs, List.mem_toFinset.1 hzs, fun z hz => hm z (List.mem_toFinset.2 hz)⟩
      obtain ⟨hPw, hzsw⟩ := hvmem zs hzs
      obtain ⟨w, hw⟩ : ∃ w, w = v zs := ⟨_, rfl⟩
      rw [← hw] at hPw hzsw hmax
      have hgp : ¬ Win (pos zs w ++ [σ (pos zs w)]) :=
        G1 _ _ ((hI1 zs hzs).1 w) (by rw [hlen]; exact hPw)
      obtain ⟨y, hy0, hy1, hy2, hy3⟩ := K σ _ hgp
      have hpl : (pos zs w ++ [σ (pos zs w)]).length = w + 1 := by simp [hlen]
      rw [hpl, hsucc] at hy0
      rw [hpl] at hy1 hy2
      obtain ⟨hpw, hyw⟩ := List.append_inj' hy0 rfl
      have hyw' : y w = σ (pos y w) := by
        rw [hpw]
        exact List.singleton_inj.1 hyw
      have hag : ∀ i < w, y i = zs i := (hposeq y zs w).1 hpw
      have hpos_le : ∀ i ≤ w, pos y i = pos zs i := fun i hi =>
        (hposeq y zs i).2 fun j hj => hag j (by omega)
      have hfol : ∀ n, P n → y n = σ (pos y n) := by
        intro n hn
        rcases lt_trichotomy n w with h | h | h
        · rw [hag n h, hpos_le n h.le]
          by_contra hne
          have := hvmin zs n hn hne
          omega
        · subst h
          exact hyw'
        · exact hy1 n h hn
      have hgood : ∀ n, ¬ Win (pos y n) := by
        intro n
        rcases le_or_gt n w with h | h
        · rw [hpos_le n h]
          exact (hI1 zs hzs).1 n
        · exact hy2 n h
      have hcoh : ∀ z ∈ l, Coh y z := by
        intro z hz
        rw [hCoh]
        intro k hk hpk
        have hagz := (hposeq y z k).1 hpk
        rcases lt_trichotomy k w with h | h | h
        · have h3 : pos zs k = pos z k := (hposeq zs z k).2 fun i hi => by
            rw [← hag i (by omega)]
            exact hagz i hi
          rw [hag k h]
          exact (hCoh zs z).1 (hI2 zs hzs z hz) k hk h3
        · subst h
          exact absurd hPw hk
        · exfalso
          obtain ⟨hPz, hzv⟩ := hvmem z hz
          have hvz := hmax z hz
          apply hzv
          rw [← hagz (v z) (by omega),
            ← (hposeq y z (v z)).2 fun j hj => hagz j (by omega)]
          exact hfol _ hPz
      exact ⟨y, fun _ => ⟨hfol, hy3, hgood, hcoh⟩⟩
    intro S hS
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨fun _ => 0, fun σ hσ => by simp [hSe] at hσ⟩
    obtain ⟨f, hf⟩ := hS.exists_eq_range hSne
    choose F hF using Step
    obtain ⟨L, hL0, hLs⟩ : ∃ L : ℕ → List (ℕ → ℕ), L 0 = [] ∧ ∀ n, L (n + 1) = F (L n) (f n) :: L n :=
      ⟨fun n => Nat.rec (motive := fun _ => List (ℕ → ℕ)) [] (fun n l => F l (f n) :: l) n,
        rfl, fun _ => rfl⟩
    have hInvL : ∀ n, Inv (L n) := by
      intro n
      induction n with
      | zero =>
        rw [hL0, hInv]
        simp
      | succ n ih =>
        obtain ⟨-, hy2, hy3, hy4⟩ := hF (L n) (f n) ih
        have ih' := (hInv _).1 ih
        rw [hLs, hInv]
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact ⟨hy3, hy2⟩
          · exact ih'.1 z hz
        · intro z hz z' hz'
          rcases List.mem_cons.1 hz with rfl | hz <;> rcases List.mem_cons.1 hz' with rfl | hz'
          · exact cohrefl _
          · exact hy4 z' hz'
          · exact cohsymm _ _ (hy4 z hz)
          · exact ih'.2 z hz z' hz'
    have hmem : ∀ n m, m < n → F (L m) (f m) ∈ L n := by
      intro n
      induction n with
      | zero =>
        intro m hm
        omega
      | succ n ih =>
        intro m hm
        rw [hLs]
        rcases Nat.lt_or_ge m n with h | h
        · exact List.mem_cons.2 (Or.inr (ih m h))
        · have hmn : m = n := by omega
          rw [hmn]
          exact List.mem_cons.2 (Or.inl rfl)
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ → ℕ, ∀ n, Y n = F (L n) (f n) := ⟨_, fun _ => rfl⟩
    have hYf : ∀ n k, P k → Y n k = f n (pos (Y n) k) := fun n => by
      rw [hY]
      exact (hF (L n) (f n) (hInvL n)).1
    have hYB : ∀ n, Y n ∉ B := fun n => by
      rw [hY]
      exact (hF _ _ (hInvL n)).2.1
    have hYc : ∀ n m, Coh (Y n) (Y m) := fun n m => by
      rw [hY, hY]
      exact ((hInv _).1 (hInvL (n + m + 1))).2 _ (hmem _ n (by omega)) _ (hmem _ m (by omega))
    obtain ⟨τ, hτ⟩ : ∃ τ : List ℕ → ℕ, ∀ q, τ q = if ∃ n, pos (Y n) q.length = q then
        Y (sInf {n | pos (Y n) q.length = q}) q.length else 0 := ⟨_, fun _ => rfl⟩
    refine ⟨τ, ?_⟩
    rw [hf]
    rintro σ ⟨n, rfl⟩ x hx1 hx2
    have hxy : ∀ k, pos x k = pos (Y n) k := by
      intro k
      induction k with
      | zero => exact (hposeq _ _ 0).2 fun i hi => absurd hi (Nat.not_lt_zero i)
      | succ k ih =>
        have hxk : x k = Y n k := by
          by_cases hk : P k
          · rw [hx1 k hk, ih, hYf n k hk]
          · have hex : ∃ m, pos (Y m) (pos (Y n) k).length = pos (Y n) k := ⟨n, by rw [hlen]⟩
            have hm := Nat.sInf_mem (s := {m | pos (Y m) k = pos (Y n) k})
              ⟨n, show pos (Y n) k = pos (Y n) k from rfl⟩
            rw [hx2 k hk, ih, hτ, if_pos hex, hlen]
            have hc := (hCoh _ _).1 (hYc (sInf {m | pos (Y m) k = pos (Y n) k}) n)
            exact hc k hk hm
        rw [hsucc, hsucc, ih, hxk]
    have hxe : x = Y n := funext fun k => (hposeq x (Y n) (k + 1)).1 (hxy (k + 1)) k (by omega)
    rw [hxe]
    exact hYB n
  intro A hI hII
  refine ⟨fun S hS => ?_, fun S hS => ?_⟩
  · obtain ⟨τ, hτ⟩ := gen Even A (fun ⟨σ, hσ⟩ => hI ⟨σ, fun x hx => hσ x hx⟩) S hS
    exact ⟨τ, fun σ hσ x hx1 hx2 => hτ σ hσ x hx1 (fun n hn => hx2 n (Nat.not_even_iff_odd.1 hn))⟩
  · obtain ⟨σ, hσ⟩ := gen Odd Aᶜ (fun ⟨τ, hτ⟩ => hII ⟨τ, fun x hx => hτ x hx⟩) S hS
    refine ⟨σ, fun τ hτ x hx1 hx2 => ?_⟩
    have := hσ τ hτ x hx2 (fun n hn => hx1 n (Nat.not_odd_iff_even.1 hn))
    by_contra h
    exact this h
