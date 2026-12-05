import OMAReductions.R_oeis_a071558_R1

-- Credit: @albenweeks
-- Every possible least prime divisor of a composite endpoint divides this modulus.
private def modulus : ℕ := 38575815313358315688341617482878245303101232570211140290063975370755186777571453577243784573790055344253592769980970722877758779116282339576177257093734990539188330276165894574505835459009772516738081562102367872220641121531388465790024393900930673819565237370342821731109740742855321066308038991245743804469396451416488511861313139671610998554332330221892089732875686233987668146798625012806699072618807626417931006694278495713054655259304013226896247173023370021414485718144495329516466143650377997150870661414792036474320322293492996652816891416241262323199907879007723834934600211171905367306988385755856202613575569100177676100643550730690139710457061209848573095008586036157646073959943672638202279970898199699836260218753456555040061427548558114739293144258835738770928291491362396163505943166942649510698849822292470903047594134437801137074452262606106034075361113985884410097004918207187179258702549058014406699067610758209027176061034032668851637514096307387022341327209953246801807564417954985935884288037335838710343813846767478459836168167354245906260315638058572654832329953241060503403143075810468566533288093555714695704528582087762934871363246020410026016474959444493830564384022345718024568512745917590255845394406891837473007373032624084908887297396423083692842166991405459462600657098870142090294496569722651531792770560363917363702542797564917431220181275290502454394110729688273389527448317515268554928740217786790025172355724831015416034049942792941750019807285034371214916722897112502313869431349041060026086784559987746355005734737802322350529456971366648589335726424016997747803031803868842760440246926183824325917362604439449248211612017269772201312824171901161405460152026334741914323692664622679146896295967366019238679358553980691265367209420355994061541004448763141504599438997819460139541548012445522392689560755566735772448665641988018885433150580809664993226806459991665785754265964186732446072228054815502643844039599953541356902225363906050969443995630478831752949343074978497250983224127779272777291925031382354509782807276065336052056608781021033135098476177102280987997705744930784396277617184018806777036629664236505484465395200000

private def coverRow (i : Fin 71) : Prop := ∀ j : Fin 71,
    let d := 71 * i.val + j.val
    0 < d → d ≤ 5000 → modulus % d = 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover0 : coverRow 0 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover1 : coverRow 1 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover2 : coverRow 2 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover3 : coverRow 3 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover4 : coverRow 4 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover5 : coverRow 5 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover6 : coverRow 6 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover7 : coverRow 7 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover8 : coverRow 8 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover9 : coverRow 9 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover10 : coverRow 10 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover11 : coverRow 11 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover12 : coverRow 12 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover13 : coverRow 13 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover14 : coverRow 14 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover15 : coverRow 15 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover16 : coverRow 16 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover17 : coverRow 17 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover18 : coverRow 18 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover19 : coverRow 19 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover20 : coverRow 20 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover21 : coverRow 21 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover22 : coverRow 22 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover23 : coverRow 23 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover24 : coverRow 24 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover25 : coverRow 25 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover26 : coverRow 26 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover27 : coverRow 27 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover28 : coverRow 28 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover29 : coverRow 29 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover30 : coverRow 30 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover31 : coverRow 31 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover32 : coverRow 32 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover33 : coverRow 33 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover34 : coverRow 34 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover35 : coverRow 35 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover36 : coverRow 36 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover37 : coverRow 37 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover38 : coverRow 38 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover39 : coverRow 39 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover40 : coverRow 40 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover41 : coverRow 41 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover42 : coverRow 42 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover43 : coverRow 43 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover44 : coverRow 44 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover45 : coverRow 45 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover46 : coverRow 46 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover47 : coverRow 47 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover48 : coverRow 48 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover49 : coverRow 49 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover50 : coverRow 50 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover51 : coverRow 51 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover52 : coverRow 52 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover53 : coverRow 53 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover54 : coverRow 54 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover55 : coverRow 55 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover56 : coverRow 56 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover57 : coverRow 57 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover58 : coverRow 58 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover59 : coverRow 59 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover60 : coverRow 60 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover61 : coverRow 61 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover62 : coverRow 62 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover63 : coverRow 63 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover64 : coverRow 64 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover65 : coverRow 65 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover66 : coverRow 66 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover67 : coverRow 67 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover68 : coverRow 68 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover69 : coverRow 69 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover70 : coverRow 70 := by
  unfold coverRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover : ∀ i j : Fin 71,
    let d := 71 * i.val + j.val
    0 < d → d ≤ 5000 → modulus % d = 0 := by
  intro i
  fin_cases i
  · exact cover0
  · exact cover1
  · exact cover2
  · exact cover3
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7
  · exact cover8
  · exact cover9
  · exact cover10
  · exact cover11
  · exact cover12
  · exact cover13
  · exact cover14
  · exact cover15
  · exact cover16
  · exact cover17
  · exact cover18
  · exact cover19
  · exact cover20
  · exact cover21
  · exact cover22
  · exact cover23
  · exact cover24
  · exact cover25
  · exact cover26
  · exact cover27
  · exact cover28
  · exact cover29
  · exact cover30
  · exact cover31
  · exact cover32
  · exact cover33
  · exact cover34
  · exact cover35
  · exact cover36
  · exact cover37
  · exact cover38
  · exact cover39
  · exact cover40
  · exact cover41
  · exact cover42
  · exact cover43
  · exact cover44
  · exact cover45
  · exact cover46
  · exact cover47
  · exact cover48
  · exact cover49
  · exact cover50
  · exact cover51
  · exact cover52
  · exact cover53
  · exact cover54
  · exact cover55
  · exact cover56
  · exact cover57
  · exact cover58
  · exact cover59
  · exact cover60
  · exact cover61
  · exact cover62
  · exact cover63
  · exact cover64
  · exact cover65
  · exact cover66
  · exact cover67
  · exact cover68
  · exact cover69
  · exact cover70


private theorem prime_of_certificate {p : ℕ} (hp : 2 ≤ p) (hb : p < 25000000)
    (hc : Nat.gcd p modulus = 1) : p.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hd := Nat.minFac_prime (by omega : p ≠ 1)
  have hsmall : p.minFac ≤ 5000 := by
    by_contra! h
    have hle := Nat.pow_le_pow_left (show 5001 ≤ p.minFac by omega) 2
    omega
  let i : Fin 71 := ⟨p.minFac / 71, by omega⟩
  let j : Fin 71 := ⟨p.minFac % 71, by omega⟩
  have he : 71 * i.val + j.val = p.minFac := Nat.div_add_mod _ _
  have h := cover i j
  dsimp only at h
  rw [he] at h
  have hdvd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_of_mod_eq_zero (h hd.pos hsmall))
  rw [hc] at hdvd
  exact hd.ne_one (Nat.dvd_one.mp hdvd)

private def row : ℕ → Array ℕ
  | 0 => #[64, 24, 33, 52, 27, 54, 11, 72, 12, 30, 69, 210, 5, 144, 3, 26, 69, 300, 8, 30, 9, 34, 105, 120, 17, 36, 54, 42, 3, 462, 1, 36, 18, 2, 147, 186, 4, 72, 39, 22, 6, 24, 17, 42, 12, 6, 15, 72, 7]
  | 1 => #[42, 84, 20, 27, 84, 42, 24, 9, 10, 63, 48, 20, 174, 3, 2, 18, 120, 6, 90, 6, 12, 6, 126, 13, 18, 60, 50, 84, 78, 9, 48, 36, 10, 210, 12, 15, 30, 6, 18, 24, 642, 40, 36, 42, 44, 3, 90, 6, 72]
  | 2 => #[33, 68, 9, 204, 18, 42, 12, 10, 30, 48, 15, 18, 6, 4, 33, 12, 7, 570, 45, 2, 9, 72, 35, 210, 27, 6, 33, 156, 1, 30, 132, 28, 99, 30, 3, 42, 18, 6, 150, 102, 8, 198, 30, 46, 15, 24, 17, 114, 21]
  | 3 => #[40, 63, 12, 6, 60, 90, 24, 12, 24, 1, 120, 48, 2, 9, 66, 2, 6, 150, 64, 90, 252, 3, 528, 30, 10, 165, 36, 5, 90, 9, 12, 39, 612, 61, 24, 18, 16, 78, 6, 34, 78, 9, 98, 105, 90, 3, 216, 63, 4]
  | 4 => #[75, 18, 6, 78, 21, 44, 12, 12, 25, 6, 39, 20, 9, 108, 11, 54, 15, 6, 102, 210, 46, 48, 75, 2, 21, 126, 7, 12, 255, 74, 36, 48, 1, 282, 9, 10, 12, 54, 8, 24, 30, 10, 24, 102, 5, 144, 60, 40, 45]
  | 5 => #[150, 5, 138, 15, 80, 30, 180, 3, 54, 12, 34, 60, 78, 24, 90, 66, 26, 183, 18, 2, 60, 54, 30, 9, 108, 36, 294, 45, 4, 33, 126, 6, 18, 33, 2, 6, 30, 5, 24, 27, 224, 9, 18, 4, 48, 216, 20, 33, 30]
  | 6 => #[30, 126, 30, 22, 6, 30, 11, 54, 33, 14, 15, 24, 15, 18, 3, 32, 30, 36, 15, 390, 12, 26, 54, 42, 1, 42, 111, 114, 15, 180, 13, 24, 6, 40, 30, 198, 5, 204, 15, 4, 12, 66, 1, 402, 42, 18, 15, 1230, 35]
  | 7 => #[66, 102, 40, 60, 510, 75, 228, 51, 96, 33, 24, 10, 30, 75, 50, 3, 30, 4, 396, 63, 12, 18, 606, 6, 18, 36, 12, 66, 264, 3, 30, 42, 20, 120, 60, 2, 12, 54, 4, 18, 90, 10, 36, 345, 50, 60, 42, 5, 84]
  | 8 => #[18, 4, 57, 66, 1, 42, 129, 10, 51, 90, 15, 18, 30, 14, 21, 270, 21, 78, 6, 16, 135, 30, 7, 114, 24, 10, 27, 150, 1, 114, 12, 32, 18, 6, 9, 132, 198, 100, 45, 216, 5, 534, 3, 24, 6, 120, 22, 78, 96]
  | 9 => #[6, 105, 96, 22, 120, 15, 40, 27, 360, 19, 6, 15, 34, 3, 120, 5, 30, 6, 8, 261, 54, 2, 192, 162, 14, 24, 222, 4, 108, 60, 140, 90, 462, 22, 114, 66, 12, 75, 78, 6, 54, 3, 4, 255, 114, 1, 60, 54, 30]
  | 10 => #[69, 114, 2, 18, 3, 6, 54, 210, 3, 12, 69, 64, 48, 30, 2, 30, 54, 60, 6, 330, 21, 24, 12, 20, 27, 6, 14, 222, 12, 28, 36, 60, 10, 36, 63, 16, 9, 342, 1, 18, 6, 56, 18, 24, 2, 6, 141, 30, 45]
  | 11 => #[12, 16, 120, 87, 46, 72, 816, 29, 18, 6, 48, 60, 156, 5, 54, 42, 14, 45, 90, 15, 30, 30, 44, 75, 60, 7, 6, 30, 12, 18, 48, 4, 24, 12, 4, 12, 126, 1, 60, 21, 20, 21, 84, 7, 6, 273, 4, 15, 108]
  | 12 => #[3, 12, 51, 4, 267, 198, 10, 24, 21, 8, 15, 42, 20, 180, 3, 2, 48, 24, 4, 48, 3, 32, 54, 30, 7, 84, 30, 26, 111, 18, 12, 228, 39, 20, 102, 102, 18, 294, 186, 8, 57, 18, 40, 144, 75, 18, 42, 126, 16]
  | 13 => #[12, 21, 2, 15, 276, 5, 54, 3, 46, 69, 192, 1, 78, 24, 36, 33, 84, 50, 24, 6, 2, 69, 42, 1, 66, 18, 14, 315, 60, 4, 132, 21, 150, 75, 96, 5, 30, 15, 90, 24, 42, 9, 132, 66, 14, 27, 42, 8, 144]
  | 14 => #[15, 2, 90, 102, 4, 6, 165, 12, 45, 30, 1, 48, 9, 220, 15, 96, 5, 18, 3, 34, 21, 18, 4, 78, 36, 6, 12, 66, 13, 24, 99, 8, 39, 210, 10, 144, 63, 8, 90, 90, 1, 18, 27, 102, 51, 24, 13, 42, 93]
  | 15 => #[36, 135, 78, 10, 48, 6, 54, 3, 168, 2, 90, 39, 8, 42, 582, 25, 30, 27, 60, 15, 30, 6, 72, 51, 8, 105, 30, 10, 18, 30, 44, 60, 120, 36, 12, 6, 16, 132, 132, 32, 300, 51, 20, 24, 372, 1, 60, 33, 18]
  | 16 => #[12, 54, 1, 480, 36, 8, 39, 54, 2, 48, 63, 4, 141, 168, 1, 492, 75, 4, 78, 12, 18, 216, 81, 22, 24, 120, 75, 54, 102, 10, 222, 6, 49, 180, 21, 270, 21, 6, 32, 42, 78, 44, 24, 252, 69, 150, 69, 54, 18]
  | 17 => #[48, 17, 114, 120, 18, 12, 192, 26, 66, 90, 18, 63, 174, 9, 12, 21, 8, 144, 414, 12, 96, 108, 4, 6, 18, 1, 48, 30, 56, 147, 42, 8, 204, 36, 40, 9, 222, 1, 510, 3, 28, 33, 36, 80, 138, 3, 18, 36, 150]
  | 18 => #[25, 18, 15, 6, 84, 198, 10, 102, 24, 20, 87, 126, 33, 66, 6, 12, 6, 498, 4, 54, 75, 12, 3, 204, 4, 342, 48, 2, 54, 114, 7, 186, 273, 50, 21, 132, 3, 78, 84, 64, 15, 30, 43, 54, 84, 8, 6, 162, 35]
  | 19 => #[30, 3, 6, 45, 24, 16, 18, 6, 10, 105, 120, 15, 12, 192, 26, 30, 78, 3, 18, 54, 10, 18, 18, 5, 84, 15, 12, 9, 162, 21, 156, 78, 46, 132, 270, 5, 252, 33, 92, 21, 120, 2, 60, 117, 114, 69, 300, 7, 102]
  | 20 => #[6, 170, 72, 6, 8, 240, 9, 12, 9, 42, 1, 6, 48, 16, 78, 1290, 21, 48, 15, 268, 54, 60, 2, 48, 18, 196, 75, 108, 6, 252, 9, 74, 27, 42, 12, 6, 21, 22, 15, 60, 20, 306, 12, 38, 72, 234, 1, 48, 39]
  | 21 => #[110, 24, 36, 27, 480, 162, 46, 21, 270, 21, 42, 36, 26, 12, 6, 3, 6, 6, 10, 51, 198, 1, 186, 15, 8, 48, 30, 11, 258, 39, 22, 15, 120, 62, 30, 45, 14, 114, 192, 10, 510, 39, 50, 33, 12, 17, 186, 195, 40]
  | 22 => #[21, 198, 15, 36, 15, 56, 18, 150, 11, 30, 3, 10, 21, 180, 27, 84, 27, 10, 39, 252, 7, 90, 30, 20, 15, 162, 15, 24, 9, 18, 54, 132, 15, 126, 93, 16, 12, 54, 20, 18, 48, 18, 39, 24, 47, 90, 78, 6, 60]
  | 23 => #[60, 2, 30, 81, 14, 33, 102, 2, 30, 84, 50, 63, 30, 4, 30, 357, 12, 3, 570, 14, 138, 21, 12, 9, 6, 35, 36, 168, 6, 24, 120, 4, 18, 111, 66, 33, 30, 7, 330, 6, 22, 117, 12, 11, 36, 57, 36, 27, 24]
  | 24 => #[21, 912, 33, 22, 39, 126, 3, 18, 3, 84, 174, 48, 2, 12, 15, 30, 27, 6, 63, 156, 75, 8, 24, 42, 4, 36, 30, 2, 57, 450, 26, 78, 6, 48, 21, 84, 52, 54, 18, 34, 9, 42, 3, 480, 54, 10, 15, 120, 7]
  | 25 => #[6, 30, 68, 24, 48, 5, 30, 90, 24, 12, 66, 20, 12, 24, 70, 51, 126, 7, 6, 27, 10, 54, 12, 2, 78, 24, 100, 30, 18, 25, 156, 36, 8, 6, 390, 1, 564, 63, 4, 15, 126, 5, 12, 54, 70, 21, 24, 5, 66]
  | 26 => #[27, 10, 6, 48, 1, 162, 189, 24, 3, 6, 45, 84, 156, 28, 78, 348, 16, 174, 3, 22, 42, 84, 5, 132, 87, 42, 30, 576, 23, 96, 12, 20, 24, 90, 12, 42, 84, 26, 15, 270, 23, 144, 171, 18, 57, 48, 6, 90, 12]
  | 27 => #[14, 18, 210, 34, 108, 9, 28, 15, 60, 15, 276, 78, 20, 39, 102, 2, 348, 69, 4, 42, 18, 3, 264, 15, 98, 87, 90, 19, 66, 63, 58, 27, 606, 30, 42, 12, 98, 6, 90, 7, 84, 33, 4, 54, 12, 6, 132, 15, 14]
  | 28 => #[3, 30, 57, 300, 6, 8, 12, 108, 9, 174, 3, 6, 48, 420, 5, 42, 27, 28, 21, 90, 2, 66, 18, 44, 24, 228, 7, 150, 96, 150, 27, 36, 17, 96, 189, 2, 39, 42, 21, 36, 42, 16, 48, 570, 6, 18, 3, 2, 159]
  | 29 => #[30, 23, 54, 27, 10, 30, 780, 4, 150, 69, 20, 15, 348, 5, 36, 30, 28, 3, 48, 20, 24, 33, 26, 15, 606, 6, 42, 75, 38, 171, 36, 8, 6, 147, 16, 15, 72, 33, 192, 66, 6, 87, 102, 23, 6, 84, 22, 27, 42]
  | 30 => #[20, 240, 30, 80, 3, 54, 39, 120, 21, 100, 21, 246, 13, 30, 3, 10, 105, 78, 7, 198, 126, 4, 180, 54, 3, 36, 69, 38, 45, 168, 5, 186, 42, 26, 33, 6, 30, 78, 15, 48, 15, 276, 2, 24, 48, 90, 36, 12, 19]
  | 31 => #[12, 291, 40, 132, 24, 2, 96, 66, 70, 63, 300, 4, 6, 12, 2, 93, 264, 29, 192, 96, 12, 9, 54, 55, 36, 15, 50, 21, 30, 11, 72, 36, 60, 12, 12, 7, 66, 99, 22, 6, 90, 5, 114, 60, 42, 3, 120, 34, 42]
  | 32 => #[21, 38, 54, 66, 3, 78, 213, 6, 84, 90, 6, 18, 30, 16, 3, 186, 2, 6, 39, 22, 12, 138, 25, 84, 63, 24, 33, 60, 6, 30, 6, 62, 6, 30, 7, 12, 3, 14, 90, 60, 5, 12, 210, 44, 63, 18, 8, 744, 54]
  | 33 => #[12, 18, 30, 36, 90, 78, 4, 57, 180, 5, 78, 63, 2, 150, 6, 10, 72, 18, 6, 69, 522, 9, 42, 54, 36, 3, 42, 2, 54, 39, 68, 66, 132, 1, 54, 18, 10, 42, 60, 1, 90, 102, 18, 30, 6, 15, 78, 12, 4]
  | 34 => #[9, 210, 5, 42, 60, 54, 408, 48, 3, 6, 39, 10, 36, 18, 15, 96, 15, 34, 78, 114, 14, 72, 45, 8, 24, 6, 28, 24, 12, 24, 21, 210, 6, 12, 45, 6, 3, 126, 7, 336, 75, 12, 3, 12, 16, 66, 3, 20, 108]
  | 35 => #[510, 16, 210, 111, 8, 15, 306, 20, 192, 30, 104, 45, 132, 5, 30, 60, 50, 258, 36, 2, 186, 75, 40, 27, 48, 14, 294, 18, 8, 45, 6, 15, 168, 69, 72, 39, 30, 30, 78, 45, 26, 9, 18, 4, 90, 36, 20, 63, 12]
  | 36 => #[13, 24, 9, 38, 81, 42, 14, 6, 60, 12, 60, 204, 5, 282, 27, 30, 15, 120, 20, 120, 165, 70, 24, 90, 7, 192, 9, 16, 33, 138, 15, 84, 36, 152, 9, 12, 26, 36, 3, 4, 153, 24, 19, 60, 57, 10, 45, 330, 3]
  | 37 => #[102, 12, 34, 84, 150, 1, 648, 21, 44, 30, 18, 13, 156, 156, 10, 3, 78, 4, 90, 42, 28, 30, 84, 30, 78, 6, 82, 66, 66, 12, 48, 15, 6, 90, 108, 3, 570, 51, 60, 318, 6, 3, 30, 45, 2, 81, 78, 65, 474]
  | 38 => #[45, 10, 195, 234, 35, 12, 9, 52, 21, 6, 8, 126, 72, 16, 66, 72, 1, 420, 120, 34, 33, 72, 10, 264, 120, 18, 57, 60, 15, 396, 12, 20, 162, 54, 5, 72, 9, 20, 69, 36, 2, 12, 57, 10, 21, 42, 6, 30, 156]
  | 39 => #[54, 123, 30, 3, 90, 15, 30, 33, 30, 1, 66, 435, 44, 3, 186, 21, 120, 15, 90, 6, 84, 27, 12, 33, 14, 60, 12, 7, 30, 21, 14, 363, 48, 33, 60, 45, 38, 48, 102, 1, 216, 45, 20, 18, 6, 4, 48, 6, 38]
  | 40 => #[84, 54, 2, 78, 42, 6, 39, 378, 2, 12, 186, 36, 72, 42, 5, 24, 51, 8, 63, 78, 11, 60, 18, 6, 150, 60, 36, 138, 12, 30, 195, 330, 17, 138, 117, 20, 66, 12, 8, 48, 9, 10, 3, 60, 5, 6, 15, 58, 9]
  | 41 => #[102, 19, 36, 15, 76, 15, 30, 15, 12, 30, 18, 84, 54, 2, 18, 12, 20, 21, 60, 12, 138, 36, 24, 30, 6, 25, 6, 75, 48, 3, 12, 20, 144, 93, 2, 57, 144, 16, 18, 6, 22, 51, 6, 47, 168, 120, 4, 21, 30]
  | 42 => #[12, 192, 6, 230, 105, 42, 2, 126, 75, 62, 6, 18, 16, 66, 60, 2, 15, 60, 10, 48, 12, 28, 9, 84, 17, 24, 30, 54, 66, 12, 6, 120, 69, 54, 45, 114, 2, 36, 36, 8, 21, 312, 9, 30, 27, 6, 27, 456, 60]
  | 43 => #[30, 3, 22, 195, 24, 2, 210, 78, 14, 15, 252, 1, 48, 24, 16, 3, 30, 10, 696, 84, 122, 3, 30, 35, 84, 27, 68, 12, 114, 14, 78, 66, 52, 90, 60, 28, 72, 78, 10, 165, 162, 3, 18, 45, 90, 102, 252, 7, 30]
  | 44 => #[9, 98, 93, 48, 1, 6, 30, 26, 165, 390, 1, 168, 12, 110, 60, 270, 5, 18, 57, 64, 66, 30, 33, 222, 45, 14, 12, 42, 15, 270, 6, 22, 36, 132, 9, 84, 30, 68, 3, 480, 50, 42, 15, 2, 21, 126, 3, 6, 75]
  | 45 => #[14, 75, 222, 1, 270, 15, 16, 12, 138, 5, 60, 24, 68, 3, 78, 16, 174, 3, 18, 180, 150, 6, 168, 12, 28, 69, 30, 33, 12, 60, 34, 15, 18, 5, 150, 66, 26, 72, 144, 25, 6, 180, 30, 21, 222, 34, 60, 15, 74]
  | 46 => #[12, 126, 40, 18, 18, 2, 390, 96, 17, 210, 105, 46, 30, 318, 5, 168, 6, 34, 3, 48, 7, 24, 81, 58, 6, 330, 1, 870, 12, 12, 105, 234, 4, 12, 30, 20, 51, 114, 10, 6, 132, 24, 9, 42, 13, 102, 6, 50, 30]
  | 47 => #[48, 30, 264, 36, 80, 42, 108, 5, 66, 72, 38, 18, 210, 40, 18, 12, 2, 216, 6, 7, 30, 27, 24, 36, 420, 6, 42, 9, 10, 102, 90, 3, 36, 120, 30, 15, 18, 5, 6, 120, 20, 18, 384, 11, 12, 42, 130, 6, 474]
  | 48 => #[2, 42, 198, 6, 111, 30, 2, 72, 9, 124, 57, 312, 78, 60, 21, 52, 54, 552, 31, 84, 60, 4, 3, 30, 20, 210, 6, 52, 9, 30, 42, 60, 18, 6, 54, 12, 10, 12, 69, 24, 138, 24, 27, 60, 9, 8, 90, 258, 21]
  | 49 => #[6, 123, 6, 15, 204, 9, 18, 3, 2, 15, 150, 3, 42, 42, 10, 201, 78, 13, 18, 69, 24, 3, 66, 2, 66, 45, 92, 9, 102, 70, 96, 225, 4, 15, 114, 1, 492, 75, 38, 6, 30, 47, 78, 87, 34, 6, 342, 14, 150]
  | 50 => #[84, 16, 42, 36, 10, 84, 51, 48, 30, 162, 4, 24, 42, 12, 27, 144, 5, 192, 15, 12, 51, 84, 10, 6, 3, 10, 90, 12, 3, 12, 9, 56, 105, 114, 5, 24, 21, 40, 15, 18, 1, 60, 18, 2, 12, 66, 11, 138, 9]
  | 51 => #[32, 366, 174, 115, 84, 57, 250, 81, 312, 6, 372, 15, 14, 33, 42, 18, 96, 144, 8, 21, 198, 5, 276, 48, 50, 3, 54, 4, 60, 51, 22, 39, 144, 15, 60, 42, 10, 15, 60, 6, 138, 129, 24, 108, 384, 3, 24, 99, 18]
  | 52 => #[81, 102, 40, 276, 3, 20, 33, 6, 16, 30, 24, 92, 180, 24, 3, 30, 48, 14, 21, 132, 25, 12, 9, 124, 147, 24, 13, 24, 30, 102, 9, 90, 1, 504, 72, 8, 30, 306, 6, 18, 6, 28, 45, 450, 15, 6, 90, 30, 21]
  | 53 => #[180, 11, 300, 81, 76, 63, 18, 15, 96, 84, 88, 18, 72, 14, 54, 192, 40, 3, 126, 15, 222, 36, 128, 6, 6, 10, 54, 45, 156, 54, 30, 1, 78, 21, 14, 12, 72, 8, 84, 24, 8, 72, 90, 39, 6, 63, 18, 252, 24]
  | 54 => #[4, 30, 12, 48, 15, 366, 2, 60, 60, 20, 129, 90, 2, 318, 66, 4, 33, 6, 18, 126, 24, 32, 30, 180, 50, 234, 537, 30, 12, 780, 19, 18, 60, 20, 51, 6, 5, 180, 102, 24, 6, 12, 6, 252, 51, 4, 120, 30, 18]
  | 55 => #[90, 39, 8, 66, 18, 1, 84, 90, 16, 48, 120, 11, 132, 102, 18, 150, 300, 8, 6, 12, 44, 75, 108, 9, 402, 36, 16, 72, 78, 53, 6, 36, 48, 21, 60, 1, 516, 27, 24, 57, 6, 5, 42, 9, 9, 9, 9, 9, 9]
  | _ => #[]

private def input (i : Fin 56) (j : Fin 49) : ℕ := min (17262 + 49 * i.val + j.val) 20000
private def witness (i : Fin 56) (j : Fin 49) : ℕ := (row i.val)[j.val]!

private def witnessesRow (i : Fin 56) : Prop := ∀ j : Fin 49,
    let n := input i j
    let k := witness i j
    1 ≤ k ∧ 2 ≤ n*k-1 ∧ n*k+1 < 25000000 ∧
    Nat.gcd (n*k-1) modulus = 1 ∧ Nat.gcd (n*k+1) modulus = 1 ∧
    (5*k)^2 < 48^2*n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses0 : witnessesRow 0 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses1 : witnessesRow 1 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses2 : witnessesRow 2 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses3 : witnessesRow 3 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses4 : witnessesRow 4 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses5 : witnessesRow 5 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses6 : witnessesRow 6 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses7 : witnessesRow 7 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses8 : witnessesRow 8 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses9 : witnessesRow 9 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses10 : witnessesRow 10 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses11 : witnessesRow 11 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses12 : witnessesRow 12 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses13 : witnessesRow 13 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses14 : witnessesRow 14 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses15 : witnessesRow 15 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses16 : witnessesRow 16 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses17 : witnessesRow 17 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses18 : witnessesRow 18 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses19 : witnessesRow 19 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses20 : witnessesRow 20 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses21 : witnessesRow 21 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses22 : witnessesRow 22 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses23 : witnessesRow 23 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses24 : witnessesRow 24 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses25 : witnessesRow 25 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses26 : witnessesRow 26 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses27 : witnessesRow 27 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses28 : witnessesRow 28 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses29 : witnessesRow 29 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses30 : witnessesRow 30 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses31 : witnessesRow 31 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses32 : witnessesRow 32 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses33 : witnessesRow 33 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses34 : witnessesRow 34 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses35 : witnessesRow 35 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses36 : witnessesRow 36 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses37 : witnessesRow 37 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses38 : witnessesRow 38 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses39 : witnessesRow 39 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses40 : witnessesRow 40 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses41 : witnessesRow 41 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses42 : witnessesRow 42 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses43 : witnessesRow 43 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses44 : witnessesRow 44 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses45 : witnessesRow 45 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses46 : witnessesRow 46 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses47 : witnessesRow 47 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses48 : witnessesRow 48 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses49 : witnessesRow 49 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses50 : witnessesRow 50 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses51 : witnessesRow 51 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses52 : witnessesRow 52 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses53 : witnessesRow 53 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses54 : witnessesRow 54 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses55 : witnessesRow 55 := by
  unfold witnessesRow
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnesses : ∀ (i : Fin 56) (j : Fin 49),
    let n := input i j
    let k := witness i j
    1 ≤ k ∧ 2 ≤ n*k-1 ∧ n*k+1 < 25000000 ∧
    Nat.gcd (n*k-1) modulus = 1 ∧ Nat.gcd (n*k+1) modulus = 1 ∧
    (5*k)^2 < 48^2*n := by
  intro i
  fin_cases i
  · exact witnesses0
  · exact witnesses1
  · exact witnesses2
  · exact witnesses3
  · exact witnesses4
  · exact witnesses5
  · exact witnesses6
  · exact witnesses7
  · exact witnesses8
  · exact witnesses9
  · exact witnesses10
  · exact witnesses11
  · exact witnesses12
  · exact witnesses13
  · exact witnesses14
  · exact witnesses15
  · exact witnesses16
  · exact witnesses17
  · exact witnesses18
  · exact witnesses19
  · exact witnesses20
  · exact witnesses21
  · exact witnesses22
  · exact witnesses23
  · exact witnesses24
  · exact witnesses25
  · exact witnesses26
  · exact witnesses27
  · exact witnesses28
  · exact witnesses29
  · exact witnesses30
  · exact witnesses31
  · exact witnesses32
  · exact witnesses33
  · exact witnesses34
  · exact witnesses35
  · exact witnesses36
  · exact witnesses37
  · exact witnesses38
  · exact witnesses39
  · exact witnesses40
  · exact witnesses41
  · exact witnesses42
  · exact witnesses43
  · exact witnesses44
  · exact witnesses45
  · exact witnesses46
  · exact witnesses47
  · exact witnesses48
  · exact witnesses49
  · exact witnesses50
  · exact witnesses51
  · exact witnesses52
  · exact witnesses53
  · exact witnesses54
  · exact witnesses55


private theorem least_bound (n k : ℕ) (hn : 17261 < n)
    (twin : 1 ≤ k ∧ (n*k-1).Prime ∧ (n*k+1).Prime)
    (hsq : (5*k)^2 < 48^2*n) :
    (OMA.S_oeis_a071558.a n : ℝ) < Real.sqrt (n:ℝ) * Real.log n := by
  have hleast : OMA.S_oeis_a071558.a n ≤ k := Nat.sInf_le twin
  have hsq' : (5*(k:ℝ))^2 < 48^2*(n:ℝ) := by exact_mod_cast hsq
  have hk' : 5*(k:ℝ) < 48 * Real.sqrt n := by
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (Nat.cast_nonneg k))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 48) (Real.sqrt_nonneg _))).mp
    rwa [mul_pow (48:ℝ), Real.sq_sqrt (by positivity)]
  have hbase : (2:ℝ)^14 ≤ (n:ℝ) := by exact_mod_cast (show 2^14 ≤ n by omega)
  have hlog := Real.log_le_log (show 0 < (2:ℝ)^14 by positivity) hbase
  rw [Real.log_pow] at hlog
  have hL : (48:ℝ)/5 ≤ Real.log n := by
    norm_num at hlog
    linarith only [hlog, Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg (n:ℝ))
  have hl : (OMA.S_oeis_a071558.a n : ℝ) ≤ (k:ℝ) := by exact_mod_cast hleast
  linarith

theorem OMA.solution : OMA.R_oeis_a071558_R1.H1 := by
  intro n hn hmax
  let i : Fin 56 := ⟨(n-17262)/49, by omega⟩
  let j : Fin 49 := ⟨(n-17262)%49, by omega⟩
  have he : input i j = n := by dsimp [input, i, j]; omega
  have cert := witnesses i j
  dsimp only at cert
  rw [he] at cert
  let k := witness i j
  rw [show witness i j = k from rfl] at cert
  obtain ⟨hk, hlo, hhi, hm, hp, hsq⟩ := cert
  have twin : 1 ≤ k ∧ (n*k-1).Prime ∧ (n*k+1).Prime :=
    ⟨hk, prime_of_certificate hlo (by omega) hm, prime_of_certificate (by omega) hhi hp⟩
  refine ⟨⟨k, twin⟩, ?_⟩
  exact least_bound n k hn twin hsq
