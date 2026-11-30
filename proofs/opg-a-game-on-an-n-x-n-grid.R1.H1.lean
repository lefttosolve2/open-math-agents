import OMAReductions.R_opg_a_game_on_an_n_x_n_grid_R1

/-!
# The first player wins on the 5 × 5 board

Step `opg-a-game-on-an-n-x-n-grid.R1.H1`.

The first player opens in the centre. Up to the symmetries of the board that fix the centre,
the second player has five replies. For each, a certificate lists the first player's moves in
preorder, and `check` verifies them against every reply: bit masks record the marks, a quick
scan takes any immediate win, and each listed move is checked to be legal before all replies
are explored. `check_sound` turns a successful run into a `FirstForcesWin` derivation, and
`ffw_map` carries wins across rotations and reflections.
-/

namespace OMA.GridGameH1

open OMA.S_opg_a_game_on_an_n_x_n_grid

/-- Index of a cell of the 5 × 5 board. -/
def idx (c : Cell 5) : ℕ := c.1.val * 5 + c.2.val

/-- The cell with index `i`. -/
def cellOf (i : ℕ) : Cell 5 :=
  (⟨i / 5 % 5, Nat.mod_lt _ (by decide)⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩)

theorem cellOf_idx : ∀ c : Cell 5, cellOf (idx c) = c := by decide

theorem idx_cellOf {i : ℕ} (h : i < 25) : idx (cellOf i) = i := by
  have key : ∀ j : Fin 25, idx (cellOf j.val) = j.val := by decide
  exact key ⟨i, h⟩

/-- The marks recorded by the bits of `m`. -/
def toFS (m : ℕ) : Finset (Cell 5) := Finset.univ.filter fun c => m.testBit (idx c) = true

theorem mem_toFS {m : ℕ} {c : Cell 5} : c ∈ toFS m ↔ m.testBit (idx c) = true := by
  simp [toFS]

theorem toFS_zero : toFS 0 = ∅ := by
  ext c; simp [mem_toFS]

theorem toFS_or {m i : ℕ} (hi : i < 25) : toFS (m ||| 2 ^ i) = insert (cellOf i) (toFS m) := by
  ext c
  rw [mem_toFS, Finset.mem_insert, mem_toFS, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by rw [h, cellOf_idx])
  · rintro (h | h)
    · exact Or.inr (by rw [h, idx_cellOf hi])
    · exact Or.inl h

/-- The 30 squares, as cell indices of their corners. -/
def quads : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 5, 6), (0, 2, 10, 12), (0, 3, 15, 18), (0, 4, 20, 24), (1, 2, 6, 7), (1, 3, 11, 13), (1, 4, 16, 19), (2, 3, 7, 8), (2, 4, 12, 14), (3, 4, 8, 9), (5, 6, 10, 11), (5, 7, 15, 17), (5, 8, 20, 23), (6, 7, 11, 12), (6, 8, 16, 18), (6, 9, 21, 24), (7, 8, 12, 13), (7, 9, 17, 19), (8, 9, 13, 14), (10, 11, 15, 16), (10, 12, 20, 22), (11, 12, 16, 17), (11, 13, 21, 23), (12, 13, 17, 18), (12, 14, 22, 24), (13, 14, 18, 19), (15, 16, 20, 21), (16, 17, 21, 22), (17, 18, 22, 23), (18, 19, 23, 24)]

theorem quads_sound : ∀ q ∈ quads, ∃ x₁ x₂ y₁ y₂ : Fin 5, x₁ < x₂ ∧ y₁ < y₂ ∧
    x₂.val - x₁.val = y₂.val - y₁.val ∧ idx (x₁, y₁) = q.1 ∧ idx (x₁, y₂) = q.2.1 ∧
    idx (x₂, y₁) = q.2.2.1 ∧ idx (x₂, y₂) = q.2.2.2 := by
  unfold quads idx; decide

theorem quads_complete : ∀ x₁ x₂ y₁ y₂ : Fin 5, x₁ < x₂ → y₁ < y₂ →
    x₂.val - x₁.val = y₂.val - y₁.val →
    (idx (x₁, y₁), idx (x₁, y₂), idx (x₂, y₁), idx (x₂, y₂)) ∈ quads := by
  unfold quads idx; decide

/-- Whether the marks `m` contain a square. -/
def sqB (m : ℕ) : Bool :=
  quads.any fun q => m.testBit q.1 && m.testBit q.2.1 && m.testBit q.2.2.1 && m.testBit q.2.2.2

theorem sqB_iff (m : ℕ) : sqB m = true ↔ HasSquare (toFS m) := by
  constructor
  · intro h
    obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp h
    obtain ⟨x₁, x₂, y₁, y₂, h1, h2, h3, e1, e2, e3, e4⟩ := quads_sound q hq
    simp only [Bool.and_eq_true] at hb
    exact ⟨x₁, x₂, y₁, y₂, h1, h2, h3, mem_toFS.2 (e1 ▸ hb.1.1.1), mem_toFS.2 (e2 ▸ hb.1.1.2),
      mem_toFS.2 (e3 ▸ hb.1.2), mem_toFS.2 (e4 ▸ hb.2)⟩
  · rintro ⟨x₁, x₂, y₁, y₂, h1, h2, h3, m1, m2, m3, m4⟩
    refine List.any_eq_true.mpr ⟨_, quads_complete _ _ _ _ h1 h2 h3, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨mem_toFS.1 m1, mem_toFS.1 m2⟩, mem_toFS.1 m3⟩, mem_toFS.1 m4⟩

theorem not_sq {m : ℕ} (h : sqB m = false) : ¬ HasSquare (toFS m) := by
  rw [← sqB_iff, h]; decide

/-- Cell `i` is on the board and unmarked. -/
def free (f s i : ℕ) : Bool := decide (i < 25) && !f.testBit i && !s.testBit i

theorem unocc_of_free {f s i : ℕ} (h : free f s i = true) :
    i < 25 ∧ Unoccupied (cellOf i) (toFS f) (toFS s) := by
  simp only [free, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hi, hf⟩, hs⟩ := h
  refine ⟨hi, ?_, ?_⟩ <;> rw [mem_toFS, idx_cellOf hi] <;> simp [hf, hs]

theorem free_of_unocc {f s : ℕ} {c : Cell 5} (h : Unoccupied c (toFS f) (toFS s)) :
    free f s (idx c) = true := by
  obtain ⟨hf, hs⟩ := h
  rw [mem_toFS] at hf hs
  have hlt : idx c < 25 := by
    have key : ∀ c : Cell 5, idx c < 25 := by decide
    exact key c
  simp [free, hlt, hf, hs]

/-- A cell completing a square for the first player, if a quick scan finds one. -/
def threat (f s : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Option ℕ :=
  let a := f.testBit q.1
  let b := f.testBit q.2.1
  let c := f.testBit q.2.2.1
  let d := f.testBit q.2.2.2
  if a && b && c && !d then some q.2.2.2
  else if a && b && d && !c then some q.2.2.1
  else if a && c && d && !b then some q.2.1
  else if b && c && d && !a then some q.1
  else none

/-- One second-player reply, threading the certificate. -/
def reply (k : ℕ → List ℕ → Option (List ℕ)) (f s : ℕ) (acc : Option (List ℕ)) (d : ℕ) :
    Option (List ℕ) :=
  acc.bind fun cert =>
    if free f s d then (if sqB (s ||| 2 ^ d) then none else k (s ||| 2 ^ d) cert) else some cert

/-- Checks that the first player, to move at `(f, s)`, wins by the certificate. -/
def check : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | fuel + 1, f, s, cert =>
    match (quads.filterMap (threat f s)).filter (free f s) with
    | c :: _ => if sqB (f ||| 2 ^ c) then some cert else none
    | [] =>
      match cert with
      | [] => none
      | c :: rest =>
        if free f s c then
          if sqB (f ||| 2 ^ c) then some rest
          else if (List.range 25).any (free (f ||| 2 ^ c) s) then
            (List.range 25).foldl (reply (check fuel (f ||| 2 ^ c)) (f ||| 2 ^ c) s) (some rest)
          else none
        else none

theorem foldl_reply (k : ℕ → List ℕ → Option (List ℕ)) (f s : ℕ) :
    ∀ (l : List ℕ) (acc : Option (List ℕ)) (r : List ℕ), l.foldl (reply k f s) acc = some r →
      (∃ a, acc = some a) ∧ ∀ d ∈ l, free f s d = true →
        sqB (s ||| 2 ^ d) = false ∧ ∃ cert r', k (s ||| 2 ^ d) cert = some r' := by
  intro l
  induction l with
  | nil => intro acc r h; exact ⟨⟨r, h⟩, by simp⟩
  | cons d l ih =>
    intro acc r h
    obtain ⟨⟨a, ha⟩, hl⟩ := ih _ _ h
    obtain ⟨cert, rfl⟩ : ∃ cert, acc = some cert := by
      cases acc with
      | none => simp [reply] at ha
      | some cert => exact ⟨cert, rfl⟩
    refine ⟨⟨cert, rfl⟩, ?_⟩
    intro d' hd' hfree
    rcases List.mem_cons.mp hd' with rfl | hd'
    · simp only [reply, Option.bind_some, hfree, if_true] at ha
      cases hsq : sqB (s ||| 2 ^ d') with
      | true => simp [hsq] at ha
      | false => simp only [hsq] at ha; exact ⟨rfl, cert, a, by simpa using ha⟩
    · exact hl d' hd' hfree

theorem check_sound : ∀ (fuel f s : ℕ) (cert r : List ℕ), check fuel f s cert = some r →
    sqB f = false → sqB s = false → FirstForcesWin 5 true (toFS f) (toFS s) := by
  intro fuel
  induction fuel with
  | zero => intro f s cert r h; simp [check] at h
  | succ fuel ih =>
    intro f s cert r h hf hs
    have hwin : ∀ c, free f s c = true → sqB (f ||| 2 ^ c) = true →
        FirstForcesWin 5 true (toFS f) (toFS s) := by
      intro c hc hsq
      obtain ⟨hi, hu⟩ := unocc_of_free hc
      refine FirstForcesWin.firstMove (not_sq hf) (not_sq hs) hu ?_
      rw [← toFS_or hi]
      exact FirstForcesWin.won ((sqB_iff _).1 hsq) (not_sq hs)
    unfold check at h
    split at h
    · rename_i c rest heq
      have hc : free f s c = true := by
        have : c ∈ (quads.filterMap (threat f s)).filter (free f s) := by rw [heq]; simp
        exact (List.mem_filter.mp this).2
      split at h
      · exact hwin c hc (by assumption)
      · simp at h
    · split at h
      · simp at h
      · rename_i c rest
        split at h
        · rename_i hc
          split at h
          · exact hwin c hc (by assumption)
          · rename_i hsq
            split at h
            · rename_i hex
              obtain ⟨hi, hu⟩ := unocc_of_free hc
              have hf' : sqB (f ||| 2 ^ c) = false := by simpa using hsq
              refine FirstForcesWin.firstMove (not_sq hf) (not_sq hs) hu ?_
              rw [← toFS_or hi]
              refine FirstForcesWin.secondMove (not_sq hf') (not_sq hs) ?_ ?_
              · obtain ⟨d, -, hd⟩ := List.any_eq_true.mp hex
                exact ⟨_, (unocc_of_free hd).2⟩
              · intro cell hcell
                have hfr := free_of_unocc hcell
                have hlt : idx cell < 25 := by
                  simp only [free, Bool.and_eq_true, decide_eq_true_eq] at hfr; exact hfr.1.1
                obtain ⟨-, hall⟩ := foldl_reply _ _ _ _ _ _ h
                obtain ⟨hsq', cert', r', hk⟩ := hall (idx cell) (List.mem_range.2 hlt) hfr
                have := ih _ _ _ _ hk hf' hsq'
                rwa [toFS_or hlt, cellOf_idx] at this
            · simp at h
        · simp at h

/-- Reads a chunk: base-32 digits, least significant first, below a leading 1. -/
def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n ≤ 1 then [] else n % 32 :: decode k (n / 32)

theorem toFS_pow {i : ℕ} (hi : i < 25) : toFS (2 ^ i) = insert (cellOf i) ∅ := by
  have h := toFS_or (m := 0) hi
  rwa [Nat.zero_or, toFS_zero] at h

/-- The centre. -/
def c12 : Cell 5 := cellOf 12

/-- After the opening at the centre and the reply `d`, the first player wins. -/
def P (d : Cell 5) : Prop := FirstForcesWin 5 true (insert c12 ∅) (insert d ∅)

theorem P_of_check {r : ℕ} (hr : r < 25) {cert : List ℕ}
    (h : (check 12 (2 ^ 12) (2 ^ r) cert).isSome = true) (hs : sqB (2 ^ r) = false) :
    P (cellOf r) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  have := check_sound 12 _ _ cert x hx (by decide) hs
  rwa [toFS_pow (by decide), toFS_pow hr] at this

/-- Rotation by a quarter turn. -/
def rot (c : Cell 5) : Cell 5 := (c.2, c.1.rev)

/-- The inverse rotation. -/
def rot' (c : Cell 5) : Cell 5 := (c.2.rev, c.1)

/-- Reflection in the main diagonal. -/
def tr (c : Cell 5) : Cell 5 := (c.2, c.1)

theorem hasSquare_rot {f : Finset (Cell 5)} (h : HasSquare f) : HasSquare (f.image rot) := by
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hd, h11, h12, h21, h22⟩ := h
  refine ⟨y₁, y₂, x₂.rev, x₁.rev, hy, ?_, ?_, Finset.mem_image.2 ⟨_, h21, rfl⟩,
    Finset.mem_image.2 ⟨_, h11, rfl⟩, Finset.mem_image.2 ⟨_, h22, rfl⟩,
    Finset.mem_image.2 ⟨_, h12, rfl⟩⟩
  · rw [Fin.lt_def] at hx ⊢; simp only [Fin.val_rev]; omega
  · rw [Fin.lt_def] at hx; simp only [Fin.val_rev]; omega

theorem hasSquare_rot' {f : Finset (Cell 5)} (h : HasSquare f) : HasSquare (f.image rot') := by
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hd, h11, h12, h21, h22⟩ := h
  refine ⟨y₂.rev, y₁.rev, x₁, x₂, ?_, hx, ?_, Finset.mem_image.2 ⟨_, h12, rfl⟩,
    Finset.mem_image.2 ⟨_, h22, rfl⟩, Finset.mem_image.2 ⟨_, h11, rfl⟩,
    Finset.mem_image.2 ⟨_, h21, rfl⟩⟩
  · rw [Fin.lt_def] at hy ⊢; simp only [Fin.val_rev]; omega
  · rw [Fin.lt_def] at hy; simp only [Fin.val_rev]; omega

theorem hasSquare_tr {f : Finset (Cell 5)} (h : HasSquare f) : HasSquare (f.image tr) := by
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hd, h11, h12, h21, h22⟩ := h
  exact ⟨y₁, y₂, x₁, x₂, hy, hx, hd.symm, Finset.mem_image.2 ⟨_, h11, rfl⟩,
    Finset.mem_image.2 ⟨_, h21, rfl⟩, Finset.mem_image.2 ⟨_, h12, rfl⟩,
    Finset.mem_image.2 ⟨_, h22, rfl⟩⟩

/-- A winning derivation moves along any square-preserving bijection of the board. -/
theorem ffw_map (g h : Cell 5 → Cell 5) (hgh : ∀ c, h (g c) = c) (hhg : ∀ c, g (h c) = c)
    (hg : ∀ f : Finset (Cell 5), HasSquare f → HasSquare (f.image g))
    (hh : ∀ f : Finset (Cell 5), HasSquare f → HasSquare (f.image h))
    {t : Bool} {f s : Finset (Cell 5)} (hw : FirstForcesWin 5 t f s) :
    FirstForcesWin 5 t (f.image g) (s.image g) := by
  have back : ∀ f : Finset (Cell 5), HasSquare (f.image g) → HasSquare f := by
    intro f H
    have := hh _ H
    rwa [Finset.image_image, show h ∘ g = id from funext hgh, Finset.image_id] at this
  have mem : ∀ (c : Cell 5) (f : Finset (Cell 5)), g c ∈ f.image g → c ∈ f := by
    intro c f hm
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hm
    have : a = c := by rw [← hgh a, he, hgh]
    exact this ▸ ha
  induction hw with
  | won hf hs => exact .won (hg _ hf) (fun H => hs (back _ H))
  | firstMove hf hs hc _ ih =>
    rw [Finset.image_insert] at ih
    exact .firstMove (fun H => hf (back _ H)) (fun H => hs (back _ H))
      ⟨fun hm => hc.1 (mem _ _ hm), fun hm => hc.2 (mem _ _ hm)⟩ ih
  | secondMove hf hs hex _ ih =>
    refine .secondMove (fun H => hf (back _ H)) (fun H => hs (back _ H)) ?_ ?_
    · obtain ⟨c, hc⟩ := hex
      exact ⟨g c, fun hm => hc.1 (mem _ _ hm), fun hm => hc.2 (mem _ _ hm)⟩
    · intro cell hcell
      have hc' : Unoccupied (h cell) _ _ :=
        ⟨fun hm => hcell.1 (Finset.mem_image.2 ⟨_, hm, hhg cell⟩),
          fun hm => hcell.2 (Finset.mem_image.2 ⟨_, hm, hhg cell⟩)⟩
      have := ih (h cell) hc'
      rwa [Finset.image_insert, hhg] at this

theorem P_rot (d : Cell 5) (hd : P d) : P (rot d) := by
  have := ffw_map rot rot' (fun c => by simp [rot, rot']) (fun c => by simp [rot, rot'])
    (fun _ => hasSquare_rot) (fun _ => hasSquare_rot') hd
  simpa [Finset.image_insert, P, show rot c12 = c12 from by decide] using this

theorem P_tr (d : Cell 5) (hd : P d) : P (tr d) := by
  have := ffw_map tr tr (fun c => rfl) (fun c => rfl)
    (fun _ => hasSquare_tr) (fun _ => hasSquare_tr) hd
  simpa [Finset.image_insert, P, show tr c12 = c12 from by decide] using this

/-- Certificate for the reply at cell 24. -/
def cert24 : List ℕ := List.flatMap (decode 801) [0x141c06318c6318c8318c8318c8348c6318c6318c6699c8318c8318c835cc6318c8318c8318c831cd1318c6318c6418c6418c641ac6318c8318c8318c834cc6318c6318c6699c8318c8318c835cc6318c8318c8318c831cc6318c6318c6418c6418c6418e6318c6318c6320c6320c6320c7318c6318c6319063190631906398c6318c6318c8318c8318c831cc6318c6318c6842063197452108401084210894a4842108421084210894a48421146b8c6318c6318c6320c6418c6418e739ce439ce739ce839e0b39e8759946318c6318c634210318cba294a84a109421284210842108a94a5294a84a1084a1094210842108a94a5295094210942128421084211b10e718c6318c6318c6320ced18d2739ce739c8339ce739ce739cf15aa318bd518d1518c6318c6073c1ab8420a9294a529525294a95a108595084210844e76b5ad835ad835b06b5ad89cf56b9cd210842108a9294a529525294a95884211ad2112e6b5d6829cd736d055a0a735cd83570841525294a52a4a52952b4210b2a1084210ab9b6941cd735cd89cee69ce8318c6318c6318c8318c831906398c6318c6318c6418c83190701ce739ce739ce7080e73c16a39d6a3990741d0741d0741d0741d0741d6a39ce739ce739c8339dce739ce739d2749d2739a73b9a7420e83ad505a90741d6a41cc6318c6318c6320c6320c641c82,
  0x1318c6318c6318c8318c8318c8348d1318c6318c6418c6418c641ac6318c8318c8318c834cc6318c8318c8318c831cc6318c6318c6418c6418c6418e739c8739ce739d0739e0b39e8759946318c6318c6320c6418c6]

set_option maxHeartbeats 0 in
theorem rep24 : P (cellOf 24) :=
  P_of_check (by decide) (cert := cert24) (by decide +kernel) (by decide)

/-- Certificate for the reply at cell 15. -/
def cert15 : List ℕ := List.flatMap (decode 801) [0x28421084210844a52421084210d10842108421084210856158565210842108421129490842108436ca1210842108421088c628421084220842108421081084210842108481204851d7294908421084550894a4842108421a210842108421084210ac2b0aca5585650aca10842108421084210842b0ac2b2842108421084210842158561594842108421118c50842108436d142108421088c62842108421a842108421118c50842108436d1b46d1318c6318c6418c83190638ad1946d68da368c6d1b5a368da368da30108421084210842108561585650842108421084210842b0ac2b2aca10842108421084210842b0ac2b2aca12108421084210894a48421084355612108421084210894a48421084344210842108421084210ac2b594d6b491435b08b5ad6b5ad6d1ad6cace]

set_option maxHeartbeats 0 in
theorem rep15 : P (cellOf 15) :=
  P_of_check (by decide) (cert := cert15) (by decide +kernel) (by decide)

/-- Certificate for the reply at cell 2. -/
def cert2 : List ℕ := List.flatMap (decode 801) [0x1bcaf29dda16cef26cef2ba47748d231a6f7bde5294a57bcaf294a77bdda8298e739ce739ce739ef395e7243a4739ce769ce739ce739ce73c63139ce73b4c6318c6318c6318d0840c631946318c6318c6318c684206318ca39ce739ce739ce78c62739ce7698c6318c6318c631a10818c6328ca84150541505415054157685d2686ed09203084210852108421084210842194a530d5354a46d1846118461184611846118684034356d5ad1a5b70dda16dc37686430486090c121824305080a10142028404860a5618a0314252b04c0300c0300c02db86ed0c0300c0379403795e53bb42d9de4d9de5748ee91a4634def7bca5294af795e5294ef7bb5050942509425094250942509425bce412de721a135184b72c9d72c9d54dcb72dcb72dcb54dcb54dcb72dca8bce579c9ad884b0541491a4691a46918d291842108421086f7b94210842108437bdca91d5354d5291a1b1828a1284a1284a1284a1284a12842582a2d0962d2860a8287294a524210845508ac9084d5b29042108421906520cead94aad1be10542108421052a172c9d72c9d54dcb72dcb72dcb54dcb54dcb72dcad84210842108220a828d59b901aba680cdc80d6b5ad6b3755d39baa9ad6b3ad6a80d6b5a9ead7c0e739ce739ce739cf18c4e739da6318c6318c6318c634210318ca8b4f0518c6318c6318c6318c6842063194b,
  0x98c6318c6318c631a10818c6328c6318c6318c6318d0840c631946318c6318c6318c684206318ca318c6318c6318c634210318c6518c6318c6318c631a10818c6328c6318c6318c6318d0840c631946318c6318c6318c684206318cabb42e934376849018421084290842108421084210ca52986a9aa52368c2308c2308c2308c2308c34201a1ab6ad68d2db86ed0b6e1bb432182430486090c121828405080a101420243052b0c5018a12958260180601806016dc376860180601bca01]

set_option maxHeartbeats 0 in
theorem rep2 : P (cellOf 2) :=
  P_of_check (by decide) (cert := cert2) (by decide +kernel) (by decide)

/-- Certificate for the reply at cell 6. -/
def cert6 : List ℕ := List.flatMap (decode 801) [0xb90d721ae435c86b90db42286a1a86a1a86d9424350d10842108421084215856159486a1b89e2789a1a86a1a86a1a86b9c86a1cdb42308b84ac5e118454a5394a5294e5294a5294e162f08c238bc2308c2308c2308c2308c2308d9c86b90db4236846d08a1cd721ae4350e6a1cd721b2]

set_option maxHeartbeats 0 in
theorem rep6 : P (cellOf 6) :=
  P_of_check (by decide) (cert := cert6) (by decide +kernel) (by decide)

/-- Certificate for the reply at cell 7. -/
def cert7 : List ℕ := List.flatMap (decode 801) [0x309421094210942108421084211529ca5294a5294e5294a5294e1294e5294a5294a7294a5294a70a10942128421284210842108423084a10942109421084210842115294e5294a5294e5294a5294e1384a5294e5294a5294e5294a5294e142128421284250842108421084610942109421284210842108422a529ca5294a529ca5294a529c25294e5294a5294e5294a5294e142128421284212842108421084610942109421094210842108422a529ca5294a5294e5294a529c25294e5294a5294a7294a5294e142128421284212842108421084610942109421094210842108422a529ca5294a5294e5294a529c28425084250842508421284212842128416b5ad7092d7092d6b5ac308421284212842128421081a0384250842508425082d6b5ae125ae125ad6b58e108425084250842508421044030842128421284212842109421094210942108403084210842128414b73610842068221094210942109421084a1084a1084a108420384210842109420a5b9b084210440d08a94a7294a5294a5394a5294a70a109421094210942108421084236]

set_option maxHeartbeats 0 in
theorem rep7 : P (cellOf 7) :=
  P_of_check (by decide) (cert := cert7) (by decide +kernel) (by decide)

theorem allP (i : ℕ) (hi : i < 25) (hd : cellOf i ≠ c12) : P (cellOf i) := by
  interval_cases i
  · have h := P_rot _ (P_rot _ (rep24))
    rwa [show rot (rot (cellOf 24)) = cellOf 0 from by decide] at h
  · have h := P_rot _ (rep15)
    rwa [show rot (cellOf 15) = cellOf 1 from by decide] at h
  · exact rep2
  · have h := P_tr _ (rep15)
    rwa [show tr (cellOf 15) = cellOf 3 from by decide] at h
  · have h := P_tr _ (P_rot _ (rep24))
    rwa [show tr (rot (cellOf 24)) = cellOf 4 from by decide] at h
  · have h := P_tr _ (P_rot _ (rep15))
    rwa [show tr (rot (cellOf 15)) = cellOf 5 from by decide] at h
  · exact rep6
  · exact rep7
  · have h := P_rot _ (rep6)
    rwa [show rot (cellOf 6) = cellOf 8 from by decide] at h
  · have h := P_rot _ (P_rot _ (rep15))
    rwa [show rot (rot (cellOf 15)) = cellOf 9 from by decide] at h
  · have h := P_tr _ (rep2)
    rwa [show tr (cellOf 2) = cellOf 10 from by decide] at h
  · have h := P_tr _ (rep7)
    rwa [show tr (cellOf 7) = cellOf 11 from by decide] at h
  · exact absurd rfl hd
  · have h := P_rot _ (rep7)
    rwa [show rot (cellOf 7) = cellOf 13 from by decide] at h
  · have h := P_rot _ (rep2)
    rwa [show rot (cellOf 2) = cellOf 14 from by decide] at h
  · exact rep15
  · have h := P_tr _ (P_rot _ (rep6))
    rwa [show tr (rot (cellOf 6)) = cellOf 16 from by decide] at h
  · have h := P_rot _ (P_rot _ (rep7))
    rwa [show rot (rot (cellOf 7)) = cellOf 17 from by decide] at h
  · have h := P_rot _ (P_rot _ (rep6))
    rwa [show rot (rot (cellOf 6)) = cellOf 18 from by decide] at h
  · have h := P_rot _ (P_tr _ (rep15))
    rwa [show rot (tr (cellOf 15)) = cellOf 19 from by decide] at h
  · have h := P_rot _ (rep24)
    rwa [show rot (cellOf 24) = cellOf 20 from by decide] at h
  · have h := P_tr _ (P_rot _ (P_rot _ (rep15)))
    rwa [show tr (rot (rot (cellOf 15))) = cellOf 21 from by decide] at h
  · have h := P_rot _ (P_rot _ (rep2))
    rwa [show rot (rot (cellOf 2)) = cellOf 22 from by decide] at h
  · have h := P_rot _ (P_rot _ (P_rot _ (rep15)))
    rwa [show rot (rot (rot (cellOf 15))) = cellOf 23 from by decide] at h
  · exact rep24

theorem five_wins : FirstForcesWin 5 true ∅ ∅ := by
  have h0 : ¬ HasSquare (∅ : Finset (Cell 5)) := by rw [← toFS_zero]; exact not_sq (by decide)
  have h1 : ¬ HasSquare (insert c12 (∅ : Finset (Cell 5))) := by
    rw [c12, ← toFS_pow (by decide)]; exact not_sq (by decide)
  refine .firstMove (cell := c12) h0 h0 ⟨by simp, by simp⟩ (.secondMove h1 h0 ⟨cellOf 0, by unfold Unoccupied c12; decide⟩ ?_)
  intro d hd
  have hlt : idx d < 25 := by
    have key : ∀ c : Cell 5, idx c < 25 := by decide
    exact key d
  have := allP (idx d) hlt (by
    rw [cellOf_idx]; intro h; apply hd.1; rw [h]; exact Finset.mem_insert_self _ _)
  rwa [cellOf_idx] at this

end OMA.GridGameH1

theorem OMA.solution : OMA.R_opg_a_game_on_an_n_x_n_grid_R1.H1 :=
  ⟨by decide, OMA.GridGameH1.five_wins⟩
