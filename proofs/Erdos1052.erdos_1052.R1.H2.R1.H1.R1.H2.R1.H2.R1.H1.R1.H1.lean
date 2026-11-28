import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @alanaut24
-- Complete a = 6 (mod 12), a >= 128 exclusion for sole repeated 5^4.
-- Reused proofs are attributed where their corresponding sections begin.

/-!
Unchecked deterministic finite-search certificate for the virtual 5^2 ledger after cancellation of
{7,13,79,157,313} in the sole repeated-5^4 branch a = 6 modulo 12.

The checker and its soundness proof adapt the spent-ledger certificate from
@gregplumbly's PR #41247, itself based on @aroth01's checker and @adammcarter's
merged path/tail bounds. This instance changes the balance to 2048/1625,
allows all unused simple targets, and removes the small-3-source exclusion.
A separate independent exact-integer checker verified all 75,051 nodes.
GitHub Lean checking remains required; no local Lean was downloaded.
-/

namespace Erdos1052Wall6Certificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- Generate only subproducts that can fit the current candidate window.
The harmless empty product is retained even for N=0. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩


/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- Numerical hints accelerate the existing proper-divisor check. Every acceptance
still checks the strict divisor inequalities and divisibility in the kernel.
The bucket method follows the credited high-exponent checker of @ryansolves #43638. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factorHint (k : ℕ) : ℕ :=
  (if k < 260 then (if k < 130 then (if k < 65 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 133439718247 else 20226434816627) else (if k < 3 then 9853654416883079 else 26419746622073933)) else (if k < 6 then (if k < 5 then 176039326661 else 4301) else (if k < 7 then 8339 else 410503))) else (if k < 12 then (if k < 10 then (if k < 9 then 7134925891561 else 6399103841) else (if k < 11 then 1037 else 6212812446383)) else (if k < 14 then (if k < 13 then 741037 else 2556697) else (if k < 15 then 16379 else 12542413)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 16552684321 else 10387) else (if k < 19 then 31613 else 371503)) else (if k < 22 then (if k < 21 then 65821801845075131 else 506483023) else (if k < 23 then 9201671 else 63271))) else (if k < 28 then (if k < 26 then (if k < 25 then 91759 else 1614638597) else (if k < 27 then 629 else 6267407)) else (if k < 30 then (if k < 29 then 1661 else 235807) else (if k < 31 then 786071 else 135835237))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 557479 else 1515858049) else (if k < 35 then 4918283 else 18738997)) else (if k < 38 then (if k < 37 then 32542171 else 4534767406157) else (if k < 39 then 331487467447 else 25053739867))) else (if k < 44 then (if k < 42 then (if k < 41 then 52888877327 else 163) else (if k < 43 then 504641 else 736681)) else (if k < 46 then (if k < 45 then 20281 else 208351) else (if k < 47 then 28237 else 841552921)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 53131 else 137769990182561) else (if k < 51 then 1 else 1)) else (if k < 54 then (if k < 53 then 107 else 61068759721489) else (if k < 55 then 276826776552789731 else 47))) else (if k < 60 then (if k < 58 then (if k < 57 then 43476219893161 else 17) else (if k < 59 then 75241948572119669 else 29)) else (if k < 62 then (if k < 61 then 26703107233 else 30532407853) else (if k < 63 then 1011302987 else (if k < 64 then 1439705899 else 11869))))))) else (if k < 97 then (if k < 81 then (if k < 73 then (if k < 69 then (if k < 67 then (if k < 66 then 30736429 else 559) else (if k < 68 then 460009 else 9035507)) else (if k < 71 then (if k < 70 then 34687277 else 1919) else (if k < 72 then 4450935668928845437 else 258379))) else (if k < 77 then (if k < 75 then (if k < 74 then 13 else 1) else (if k < 76 then 1 else 36023)) else (if k < 79 then (if k < 78 then 16759005898648073383961 else 32719619835503) else (if k < 80 then 5938823 else 1)))) else (if k < 89 then (if k < 85 then (if k < 83 then (if k < 82 then 794903 else 11382554459) else (if k < 84 then 247 else 691331)) else (if k < 87 then (if k < 86 then 54769 else 362153129) else (if k < 88 then 15272510101 else 204493))) else (if k < 93 then (if k < 91 then (if k < 90 then 9900349 else 8843567) else (if k < 92 then 1955525429 else 33939697)) else (if k < 95 then (if k < 94 then 792319 else 731) else (if k < 96 then 983798981 else 822301))))) else (if k < 113 then (if k < 105 then (if k < 101 then (if k < 99 then (if k < 98 then 287870707 else 17) else (if k < 100 then 80362039 else 19)) else (if k < 103 then (if k < 102 then 1158164509527773 else 5023519) else (if k < 104 then 1793482338791 else 133575871))) else (if k < 109 then (if k < 107 then (if k < 106 then 2827 else 66611) else (if k < 108 then 654735593867 else 6605773687669)) else (if k < 111 then (if k < 110 then 36121927127 else 200629) else (if k < 112 then 158982101 else 1)))) else (if k < 121 then (if k < 117 then (if k < 115 then (if k < 114 then 6937697954659 else 1501) else (if k < 116 then 431 else 9889)) else (if k < 119 then (if k < 118 then 407 else 5413343) else (if k < 120 then 21281 else 40792687192147))) else (if k < 125 then (if k < 123 then (if k < 122 then 25327 else 5681) else (if k < 124 then 20874997 else 348278711)) else (if k < 127 then (if k < 126 then 639067 else 11) else (if k < 128 then 527887 else (if k < 129 then 3360281 else 4301)))))))) else (if k < 195 then (if k < 162 then (if k < 146 then (if k < 138 then (if k < 134 then (if k < 132 then (if k < 131 then 45331 else 15430805489) else (if k < 133 then 23161 else 1875709)) else (if k < 136 then (if k < 135 then 53 else 12903787) else (if k < 137 then 13 else 6678671))) else (if k < 142 then (if k < 140 then (if k < 139 then 16763537857 else 47102029) else (if k < 141 then 128372299 else 1959071)) else (if k < 144 then (if k < 143 then 403 else 16618817) else (if k < 145 then 6688808431 else 407485664855951)))) else (if k < 154 then (if k < 150 then (if k < 148 then (if k < 147 then 77362303733 else 47) else (if k < 149 then 7471 else 41921)) else (if k < 152 then (if k < 151 then 349429 else 258088609) else (if k < 153 then 7821154772292011 else 253))) else (if k < 158 then (if k < 156 then (if k < 155 then 47771 else 13) else (if k < 157 then 493141692461 else 247)) else (if k < 160 then (if k < 159 then 287224150811 else 2283413) else (if k < 161 then 13238740933 else 47329))))) else (if k < 178 then (if k < 170 then (if k < 166 then (if k < 164 then (if k < 163 then 70693892743 else 41) else (if k < 165 then 10600265357 else 92641)) else (if k < 168 then (if k < 167 then 29 else 1550153) else (if k < 169 then 17 else 30096077))) else (if k < 174 then (if k < 172 then (if k < 171 then 19699537 else 420012094068751) else (if k < 173 then 1651 else 364817711401)) else (if k < 176 then (if k < 175 then 875501 else 3298867) else (if k < 177 then 3176973413 else 50336671249)))) else (if k < 186 then (if k < 182 then (if k < 180 then (if k < 179 then 2563 else 11716807582995317) else (if k < 181 then 132319 else 2507)) else (if k < 184 then (if k < 183 then 3419 else 17201) else (if k < 185 then 491828247427 else 453947))) else (if k < 190 then (if k < 188 then (if k < 187 then 1 else 8521973) else (if k < 189 then 629 else 857107003)) else (if k < 192 then (if k < 191 then 2278973884759 else 227550037) else (if k < 193 then 247 else (if k < 194 then 187 else 13631))))))) else (if k < 227 then (if k < 211 then (if k < 203 then (if k < 199 then (if k < 197 then (if k < 196 then 8317573 else 21765389482681) else (if k < 198 then 89281 else 9540308046601)) else (if k < 201 then (if k < 200 then 25190671696511 else 1021349671) else (if k < 202 then 6403 else 676643))) else (if k < 207 then (if k < 205 then (if k < 204 then 5462831 else 2087933123) else (if k < 206 then 68156383 else 352730741)) else (if k < 209 then (if k < 208 then 295800905243 else 369689477) else (if k < 210 then 5208353 else 36157)))) else (if k < 219 then (if k < 215 then (if k < 213 then (if k < 212 then 46377290530093 else 2883623749) else (if k < 214 then 619991 else 11)) else (if k < 217 then (if k < 216 then 732817559 else 84419) else (if k < 218 then 886328105531 else 19))) else (if k < 223 then (if k < 221 then (if k < 220 then 143 else 73739083751) else (if k < 222 then 4602763 else 1075591)) else (if k < 225 then (if k < 224 then 4304444287 else 5628960311) else (if k < 226 then 1387 else 1258312635203509))))) else (if k < 243 then (if k < 235 then (if k < 231 then (if k < 229 then (if k < 228 then 10178597 else 46658918119) else (if k < 230 then 32271166759 else 3823943)) else (if k < 233 then (if k < 232 then 130851617 else 106969) else (if k < 234 then 45718921 else 67))) else (if k < 239 then (if k < 237 then (if k < 236 then 565882451 else 398411731159117) else (if k < 238 then 286139160593 else 48637694027)) else (if k < 241 then (if k < 240 then 11 else 329167657108136431) else (if k < 242 then 12632063 else 1335951851)))) else (if k < 251 then (if k < 247 then (if k < 245 then (if k < 244 then 3841388441 else 36983323) else (if k < 246 then 21409111867 else 954476643727417261)) else (if k < 249 then (if k < 248 then 17663 else 10741) else (if k < 250 then 2669 else 243961003))) else (if k < 255 then (if k < 253 then (if k < 252 then 908287594357 else 348958743025867) else (if k < 254 then 93122369 else 39830349583945609)) else (if k < 257 then (if k < 256 then 375951196097 else 31853311146698773) else (if k < 258 then 10097 else (if k < 259 then 4352731 else 187))))))))) else (if k < 390 then (if k < 325 then (if k < 292 then (if k < 276 then (if k < 268 then (if k < 264 then (if k < 262 then (if k < 261 then 253 else 33524203) else (if k < 263 then 832728735091 else 61013)) else (if k < 266 then (if k < 265 then 247 else 55773826707135797) else (if k < 267 then 5992247537237 else 620861663))) else (if k < 272 then (if k < 270 then (if k < 269 then 293227 else 127699) else (if k < 271 then 1163285203 else 122476471)) else (if k < 274 then (if k < 273 then 28951877007552367 else 858757998989) else (if k < 275 then 375148182701 else 3821024882278747)))) else (if k < 284 then (if k < 280 then (if k < 278 then (if k < 277 then 1489528238731 else 216694061) else (if k < 279 then 568034865437 else 1622942399)) else (if k < 282 then (if k < 281 then 318029 else 61254791) else (if k < 283 then 187 else 2761))) else (if k < 288 then (if k < 286 then (if k < 285 then 2095374511320359 else 13) else (if k < 287 then 106982293 else 1369464297627439)) else (if k < 290 then (if k < 289 then 21591581 else 882142363799) else (if k < 291 then 1861721 else 54971399219))))) else (if k < 308 then (if k < 300 then (if k < 296 then (if k < 294 then (if k < 293 then 876949 else 1632499) else (if k < 295 then 353081083 else 488497)) else (if k < 298 then (if k < 297 then 661231901 else 9592321) else (if k < 299 then 83 else 341))) else (if k < 304 then (if k < 302 then (if k < 301 then 11197849 else 2919646211) else (if k < 303 then 2363 else 3419)) else (if k < 306 then (if k < 305 then 9561738043 else 1529151481) else (if k < 307 then 1226269 else 204941)))) else (if k < 316 then (if k < 312 then (if k < 310 then (if k < 309 then 3948727231 else 102289) else (if k < 311 then 6191 else 42883)) else (if k < 314 then (if k < 313 then 5093 else 2539273) else (if k < 315 then 118939 else 15253823))) else (if k < 320 then (if k < 318 then (if k < 317 then 17 else 1366781205917) else (if k < 319 then 17 else 234497460913)) else (if k < 322 then (if k < 321 then 1007 else 16727772905449) else (if k < 323 then 91561 else (if k < 324 then 548789 else 375406897))))))) else (if k < 357 then (if k < 341 then (if k < 333 then (if k < 329 then (if k < 327 then (if k < 326 then 785059 else 582929603839) else (if k < 328 then 54265106689 else 31544038543)) else (if k < 331 then (if k < 330 then 187 else 1177) else (if k < 332 then 1065126821921 else 86854614791087))) else (if k < 337 then (if k < 335 then (if k < 334 then 3133421 else 689) else (if k < 336 then 2786729 else 15654642509)) else (if k < 339 then (if k < 338 then 43006889 else 77531) else (if k < 340 then 513423977 else 781)))) else (if k < 349 then (if k < 345 then (if k < 343 then (if k < 342 then 922669 else 931073) else (if k < 344 then 280565779 else 233)) else (if k < 347 then (if k < 346 then 41929547234861 else 28681) else (if k < 348 then 11407 else 5423))) else (if k < 353 then (if k < 351 then (if k < 350 then 48257 else 5886036541957) else (if k < 352 then 58898374202519051 else 10907)) else (if k < 355 then (if k < 354 then 1139 else 59) else (if k < 356 then 583 else 19494764501))))) else (if k < 373 then (if k < 365 then (if k < 361 then (if k < 359 then (if k < 358 then 359941 else 1685736481) else (if k < 360 then 1003 else 175463793271)) else (if k < 363 then (if k < 362 then 5108880671089 else 97721779259) else (if k < 364 then 196177929382627 else 84372310579075277))) else (if k < 369 then (if k < 367 then (if k < 366 then 3771591967 else 96547) else (if k < 368 then 1510017223 else 505087)) else (if k < 371 then (if k < 370 then 720239 else 1) else (if k < 372 then 283657 else 3174259)))) else (if k < 381 then (if k < 377 then (if k < 375 then (if k < 374 then 6149 else 9274722041) else (if k < 376 then 779 else 468611)) else (if k < 379 then (if k < 378 then 1 else 8569) else (if k < 380 then 8195531 else 7667))) else (if k < 385 then (if k < 383 then (if k < 382 then 292485462893 else 1) else (if k < 384 then 2141269 else 119750192507)) else (if k < 387 then (if k < 386 then 32351 else 149065247132269) else (if k < 388 then 517 else (if k < 389 then 1026634117289 else 13)))))))) else (if k < 455 then (if k < 422 then (if k < 406 then (if k < 398 then (if k < 394 then (if k < 392 then (if k < 391 then 1602263 else 2170883) else (if k < 393 then 41017384341439 else 368954339)) else (if k < 396 then (if k < 395 then 142879979 else 8173) else (if k < 397 then 1079 else 235807))) else (if k < 402 then (if k < 400 then (if k < 399 then 20556689 else 6001) else (if k < 401 then 979 else 168889782139)) else (if k < 404 then (if k < 403 then 2431 else 170791) else (if k < 405 then 273343213 else 3979829739743)))) else (if k < 414 then (if k < 410 then (if k < 408 then (if k < 407 then 2039 else 23248948549) else (if k < 409 then 7158853 else 249012803)) else (if k < 412 then (if k < 411 then 3553 else 910417274117) else (if k < 413 then 773369 else 742349))) else (if k < 418 then (if k < 416 then (if k < 415 then 551 else 179843) else (if k < 417 then 7048138733 else 90287)) else (if k < 420 then (if k < 419 then 551 else 1303951) else (if k < 421 then 1602989 else 29690051601041))))) else (if k < 438 then (if k < 430 then (if k < 426 then (if k < 424 then (if k < 423 then 31447 else 6792084443) else (if k < 425 then 556853 else 2868613)) else (if k < 428 then (if k < 427 then 1732144973 else 807857) else (if k < 429 then 10303552831 else 29))) else (if k < 434 then (if k < 432 then (if k < 431 then 98592376157 else 25537944289) else (if k < 433 then 159046679 else 30167213747)) else (if k < 436 then (if k < 435 then 440401 else 611) else (if k < 437 then 17 else 341)))) else (if k < 446 then (if k < 442 then (if k < 440 then (if k < 439 then 429504001 else 157) else (if k < 441 then 5343574618087 else 219622886197)) else (if k < 444 then (if k < 443 then 506137 else 613369) else (if k < 445 then 61304532270111061 else 2568166700009227096637))) else (if k < 450 then (if k < 448 then (if k < 447 then 187 else 8977) else (if k < 449 then 534186427 else 887789368349)) else (if k < 452 then (if k < 451 then 17133375881346745361 else 276427) else (if k < 453 then 492739 else (if k < 454 then 37 else 8891543))))))) else (if k < 488 then (if k < 471 then (if k < 463 then (if k < 459 then (if k < 457 then (if k < 456 then 31250021231 else 44838959) else (if k < 458 then 2353 else 21908485819)) else (if k < 461 then (if k < 460 then 60446177 else 172861503329383) else (if k < 462 then 1049015231 else 2537))) else (if k < 467 then (if k < 465 then (if k < 464 then 1 else 12049707527) else (if k < 466 then 311 else 6640732360372250869)) else (if k < 469 then (if k < 468 then 15083519123 else 1139) else (if k < 470 then 1271 else 4037)))) else (if k < 479 then (if k < 475 then (if k < 473 then (if k < 472 then 5820250579 else 2717) else (if k < 474 then 129713253889973 else 7411007)) else (if k < 477 then (if k < 476 then 94229052086093 else 364111) else (if k < 478 then 18811 else 5176039))) else (if k < 483 then (if k < 481 then (if k < 480 then 41 else 3817) else (if k < 482 then 30036192953 else 4897)) else (if k < 485 then (if k < 484 then 222343 else 2251937) else (if k < 486 then 4807 else (if k < 487 then 108330723787 else 683)))))) else (if k < 504 then (if k < 496 then (if k < 492 then (if k < 490 then (if k < 489 then 149246292789347 else 17851890107) else (if k < 491 then 205175737 else 14674951867)) else (if k < 494 then (if k < 493 then 955669 else 14414871119) else (if k < 495 then 231787 else 11614760262079))) else (if k < 500 then (if k < 498 then (if k < 497 then 1 else 257145782653) else (if k < 499 then 9407386573 else 520056571874299)) else (if k < 502 then (if k < 501 then 5797 else 393226691) else (if k < 503 then 904373938897 else 11)))) else (if k < 512 then (if k < 508 then (if k < 506 then (if k < 505 then 49001 else 435149) else (if k < 507 then 2215983824951 else 9593)) else (if k < 510 then (if k < 509 then 466689389 else 23) else (if k < 511 then 79453 else 66869))) else (if k < 516 then (if k < 514 then (if k < 513 then 6676391 else 280423) else (if k < 515 then 319 else 439153)) else (if k < 518 then (if k < 517 then 14872978159 else 1147) else (if k < 519 then 838269227 else (if k < 520 then 1243 else 1))))))))))

def retryHint (v : ℕ) : ℕ :=
  (if v == 187 then 11 else 1)

def hintedDivisor (v : ℕ) : ℕ :=
  let g := Nat.gcd v (factorHint ((v / 2) % 521))
  if g == v then retryHint v else g

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 3).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let d := hintedDivisor v
     decide (1 < d) && decide (d < v) && v % d == 0)

theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold hasFactor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsmall
    obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := hsmall
    exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlarge
    exact ⟨hintedDivisor v, hlarge.1.1, hlarge.1.2, Nat.dvd_of_mod_eq_zero hlarge.2⟩

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) || hasFactor F v

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 3).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 3 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 1625 * X.prod ≤ 2048 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 3 == 0 then 0
  else if (5 ^ 2 * succProd X) % 5 ^ 3 == 0 then 1 else 2

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 2048 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 1625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2048 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 5 ^ 3 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 3 ∣ 5 ^ a * s) : 5 ^ 3 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 5 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 5 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 5 ^ 3 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | hfactor
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := hasFactor_sound hfactor
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 1625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2048 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 1625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2048 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2048 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2048 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2048 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 2048 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 1625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 2048 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 1625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 3 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


/-- Proper-divisor witnesses, in frequency order. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3, 5, 7, 31, 11, 13, 19, 17, 47, 29, 23, 41, 233, 71, 37, 83, 113, 103, 9241, 59, 761, 137, 181, 61, 367, 43, 167, 67, 163, 211, 53, 1681, 109, 1447, 1531, 397, 641, 173, 97, 331, 79, 263, 523, 1381, 857, 151, 157, 223, 7477, 613, 1879, 89, 139, 2593, 127, 73, 101, 257, 1789, 1873, 353, 277, 421, 107, 1361, 347, 1163, 419, 241, 197, 131, 5197, 619, 1483, 4987, 313, 3673, 149, 577, 431, 449, 3461, 21407, 839, 8429, 467, 769, 3079, 191, 401, 1013, 317, 541, 6313, 293, 6079, 1553, 2719, 569, 887, 8941, 2239, 647, 4271, 33601, 193, 3019, 1051, 383, 14867, 5009, 1033, 239, 2131, 997, 251, 281, 743, 701, 7559, 683, 3467, 311, 229, 439, 20897, 337, 7349, 6661, 1291, 16927, 1129, 33773, 1609, 7247, 100999, 17989, 229469, 271, 2017, 179, 12703, 13261, 643, 16141, 283, 50047, 1109, 2579, 1487, 1321, 1187, 43867, 487, 26597, 3767, 373, 1307, 3907, 5261, 7823, 13367, 601, 269, 479, 571, 2473, 2767, 3541, 2683, 3391, 2063, 677, 4447, 379, 227, 1021, 2341, 25463, 1217, 3137, 3931, 57773, 14591, 1549, 3271, 4021, 62869, 6637, 13861, 66089, 2917, 3919, 2039, 5059, 659, 941, 599, 1117, 1597, 1451, 587, 42197, 13411, 2267, 457, 5969, 5323, 6199, 823, 10259, 1433, 15601, 499, 105319, 1489, 5147, 6871, 38833, 1171, 1193, 1249, 28627, 1301, 199, 1637, 1039, 4507, 1289, 12671, 1667, 20183, 2207, 4363, 1031, 4483, 739, 2609, 1259, 1283, 55381, 3251, 54979, 1009, 14447, 5371, 2203, 42461, 859, 24337, 9497, 3089, 809, 3307, 34919, 82219, 883, 27191, 11783, 907, 127033, 6427, 188159, 73939, 3733, 7811, 593, 773, 1511, 74887, 44753, 565109, 3187, 2927, 22669, 9323, 3109, 349, 4409, 4111, 2053, 17737, 6481, 11827, 3469, 18617, 673, 14411, 20333, 4421, 463, 1453, 7229, 4093, 4159, 1087, 14543, 28031, 290141, 22961, 171427, 5623, 21379, 9689, 9013, 7151, 2819, 3209, 1783, 6899, 991, 827, 821, 389, 1699, 547, 27791, 60397, 164531, 2447, 2503, 24317, 3547, 811, 5821, 1327, 20771, 16381, 1303, 1951, 12997, 11161, 607, 4831, 5749, 51197, 6277, 4943, 17191, 14083, 5563, 1583, 91771, 24109, 5399, 11959, 182803, 4253, 18301, 2209853, 2089, 19009, 7949, 25453, 307, 10531, 2801, 461, 500777, 102061, 3637, 3583, 3259, 3061, 1213, 1471, 5879, 9851, 7417, 1723, 14633, 2789, 18643, 16553, 36979, 210437, 10891, 89519, 17257, 186877, 2371, 797, 92641, 31013, 563, 2372141, 47521, 1788229, 3571, 12539, 7817, 10993, 96043, 1373, 2153, 7237, 31567, 617, 10789, 4337, 8753, 69383, 491, 47297, 7577, 758617, 3947, 1319, 4787, 3067]

/-- The least candidate not already certified harmless, capped by the window. -/
def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 3).foldl (fun b j =>
      if (5 ^ j * S) % 5 ^ 3 == 0 || decide (N < 5 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

/-! Bounded proof chunks with explicit previously proved state boundaries.
The holes pattern follows @aroth01 #42246 and the credited submission #43638. -/
/-- Bounded exhaustive search; every accepting leaf is an exact contradiction. -/
def chunkSearch (holes : List (List ℕ × List ℕ × ℕ)) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if (X, Y, N) ∈ holes then true
      else if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && chunkSearch holes fuel X Y N'
        else decide (N ∉ X) && chunkSearch holes fuel (N :: X) Y N && chunkSearch holes fuel X (N :: Y) N

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      chunkSearch holes fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [chunkSearch] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hhole : (X, Y, N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hstep : winOk X Y factors N (advance X Y N) = true ∧
            chunkSearch holes fuel X Y (advance X Y N) = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact chunk_sound C holes hh fuel X Y (advance X Y N) hstep.2 (extend C hs hstep.1)
      · have hstep : (N ∉ X ∧ chunkSearch holes fuel (N :: X) Y N = true) ∧
            chunkSearch holes fuel X (N :: Y) N = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact chunk_sound C holes hh fuel (N :: X) Y N hstep.1.2 (incl hs hy hstep.1.1)
        · exact chunk_sound C holes hh fuel X (N :: Y) N hstep.2 (excl hs hy)


-- Chunk 0: 294 search states, depth 31.
private def chunkX0 : List ℕ := [4194271, 3596287, 253951, 131071, 8191, 607, 439, 31, 19, 11, 3]
private def chunkY0 : List ℕ := [1048447, 524287, 507901, 262111, 63487, 37633, 19423, 16381, 3967, 3511, 1213, 991, 877, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked0 : chunkSearch [] 192 chunkX0 chunkY0 7192573 = true := by
  decide +kernel
private theorem chunkKill0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX0 chunkY0 7192573 → False := by
  apply chunk_sound C [] ?_ 192 chunkX0 chunkY0 7192573 chunkChecked0
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 1: 269 search states, depth 29.
private def chunkX1 : List ℕ := [2096893, 1048573, 1048447, 524287, 131071, 8191, 607, 439, 31, 19, 11, 3]
private def chunkY1 : List ℕ := [602143, 262111, 253951, 63487, 37633, 19423, 16381, 3967, 3511, 1213, 991, 877, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked1 : chunkSearch [] 192 chunkX1 chunkY1 3596287 = true := by
  decide +kernel
private theorem chunkKill1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX1 chunkY1 3596287 → False := by
  apply chunk_sound C [] ?_ 192 chunkX1 chunkY1 3596287 chunkChecked1
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 2: 332 search states, depth 23.
private def chunkX2 : List ℕ := [524287, 131071, 8191, 607, 439, 31, 19, 11, 3]
private def chunkY2 : List ℕ := [262111, 253951, 63487, 37633, 19423, 16381, 3967, 3511, 1213, 991, 877, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked2 : chunkSearch [(chunkX1, chunkY1, 3596287)] 192 chunkX2 chunkY2 602143 = true := by
  decide +kernel
private theorem chunkKill2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX2 chunkY2 602143 → False := by
  apply chunk_sound C [(chunkX1, chunkY1, 3596287)] ?_ 192 chunkX2 chunkY2 602143 chunkChecked2
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill1 C

-- Chunk 3: 370 search states, depth 31.
private def chunkX3 : List ℕ := [131071, 8191, 607, 439, 31, 19, 11, 3]
private def chunkY3 : List ℕ := [63487, 37633, 19423, 16381, 3967, 3511, 1213, 991, 877, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked3 : chunkSearch [(chunkX0, chunkY0, 7192573), (chunkX2, chunkY2, 602143)] 192 chunkX3 chunkY3 253951 = true := by
  decide +kernel
private theorem chunkKill3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX3 chunkY3 253951 → False := by
  apply chunk_sound C [(chunkX0, chunkY0, 7192573), (chunkX2, chunkY2, 602143)] ?_ 192 chunkX3 chunkY3 253951 chunkChecked3
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill0 C
  · exact chunkKill2 C

-- Chunk 4: 324 search states, depth 27.
private def chunkX4 : List ℕ := [253951, 8191, 607, 439, 31, 19, 11, 3]
private def chunkY4 : List ℕ := [131071, 63487, 37633, 19423, 16381, 3967, 3511, 1213, 991, 877, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked4 : chunkSearch [] 192 chunkX4 chunkY4 262111 = true := by
  decide +kernel
private theorem chunkKill4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX4 chunkY4 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX4 chunkY4 262111 chunkChecked4
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 5: 400 search states, depth 43.
private def chunkX5 : List ℕ := [439, 31, 19, 11, 3]
private def chunkY5 : List ℕ := [379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked5 : chunkSearch [(chunkX3, chunkY3, 253951), (chunkX4, chunkY4, 262111)] 192 chunkX5 chunkY5 607 = true := by
  decide +kernel
private theorem chunkKill5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX5 chunkY5 607 → False := by
  apply chunk_sound C [(chunkX3, chunkY3, 253951), (chunkX4, chunkY4, 262111)] ?_ 192 chunkX5 chunkY5 607 chunkChecked5
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill3 C
  · exact chunkKill4 C

-- Chunk 6: 319 search states, depth 50.
private def chunkX6 : List ℕ := [1213, 991, 607, 31, 19, 11, 3]
private def chunkY6 : List ℕ := [1279, 619, 439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked6 : chunkSearch [] 192 chunkX6 chunkY6 1759 = true := by
  decide +kernel
private theorem chunkKill6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX6 chunkY6 1759 → False := by
  apply chunk_sound C [] ?_ 192 chunkX6 chunkY6 1759 chunkChecked6
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 7: 313 search states, depth 35.
private def chunkX7 : List ℕ := [2557, 1279, 991, 607, 31, 19, 11, 3]
private def chunkY7 : List ℕ := [1213, 619, 439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked7 : chunkSearch [] 192 chunkX7 chunkY7 5113 = true := by
  decide +kernel
private theorem chunkKill7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX7 chunkY7 5113 → False := by
  apply chunk_sound C [] ?_ 192 chunkX7 chunkY7 5113 chunkChecked7
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 8: 289 search states, depth 26.
private def chunkX8 : List ℕ := [3967, 2557, 1279, 1213, 607, 31, 19, 11, 3]
private def chunkY8 : List ℕ := [5113, 991, 619, 439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked8 : chunkSearch [] 192 chunkX8 chunkY8 7933 = true := by
  decide +kernel
private theorem chunkKill8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX8 chunkY8 7933 → False := by
  apply chunk_sound C [] ?_ 192 chunkX8 chunkY8 7933 chunkChecked8
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 9: 315 search states, depth 27.
private def chunkX9 : List ℕ := [4194271, 524287, 131071, 40903, 16381, 8191, 5113, 2557, 1279, 1213, 607, 31, 19, 11, 3]
private def chunkY9 : List ℕ := [6618127, 5586943, 4813183, 1799731, 1654531, 1048573, 720763, 349183, 300823, 253951, 63487, 3967, 991, 619, 439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked9 : chunkSearch [] 192 chunkX9 chunkY9 13663231 = true := by
  decide +kernel
private theorem chunkKill9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX9 chunkY9 13663231 → False := by
  apply chunk_sound C [] ?_ 192 chunkX9 chunkY9 13663231 chunkChecked9
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 10: 353 search states, depth 21.
private def chunkX10 : List ℕ := [524287, 131071, 40903, 16381, 8191, 5113, 2557, 1279, 1213, 607, 31, 19, 11, 3]
private def chunkY10 : List ℕ := [1799731, 1654531, 1048573, 720763, 349183, 300823, 253951, 63487, 3967, 991, 619, 439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked10 : chunkSearch [(chunkX9, chunkY9, 13663231)] 192 chunkX10 chunkY10 4194271 = true := by
  decide +kernel
private theorem chunkKill10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX10 chunkY10 4194271 → False := by
  apply chunk_sound C [(chunkX9, chunkY9, 13663231)] ?_ 192 chunkX10 chunkY10 4194271 chunkChecked10
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill9 C

-- Chunk 11: 325 search states, depth 27.
private def chunkX11 : List ℕ := [40903, 16381, 8191, 5113, 2557, 1279, 1213, 607, 31, 19, 11, 3]
private def chunkY11 : List ℕ := [63487, 3967, 991, 619, 439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked11 : chunkSearch [(chunkX10, chunkY10, 4194271)] 192 chunkX11 chunkY11 131071 = true := by
  decide +kernel
private theorem chunkKill11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX11 chunkY11 131071 → False := by
  apply chunk_sound C [(chunkX10, chunkY10, 4194271)] ?_ 192 chunkX11 chunkY11 131071 chunkChecked11
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill10 C

-- Chunk 12: 255 search states, depth 29.
private def chunkX12 : List ℕ := [1279, 1213, 607, 31, 19, 11, 3]
private def chunkY12 : List ℕ := [991, 619, 439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked12 : chunkSearch [(chunkX8, chunkY8, 7933), (chunkX11, chunkY11, 131071)] 192 chunkX12 chunkY12 2557 = true := by
  decide +kernel
private theorem chunkKill12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX12 chunkY12 2557 → False := by
  apply chunk_sound C [(chunkX8, chunkY8, 7933), (chunkX11, chunkY11, 131071)] ?_ 192 chunkX12 chunkY12 2557 chunkChecked12
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill8 C
  · exact chunkKill11 C

-- Chunk 13: 295 search states, depth 20.
private def chunkX13 : List ℕ := [607, 31, 19, 11, 3]
private def chunkY13 : List ℕ := [991, 619, 439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked13 : chunkSearch [(chunkX12, chunkY12, 2557)] 192 chunkX13 chunkY13 1213 = true := by
  decide +kernel
private theorem chunkKill13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX13 chunkY13 1213 → False := by
  apply chunk_sound C [(chunkX12, chunkY12, 2557)] ?_ 192 chunkX13 chunkY13 1213 chunkChecked13
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill12 C

-- Chunk 14: 331 search states, depth 24.
private def chunkX14 : List ℕ := [607, 31, 19, 11, 3]
private def chunkY14 : List ℕ := [439, 379, 151, 127, 109, 61, 43, 37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked14 : chunkSearch [(chunkX6, chunkY6, 1759), (chunkX7, chunkY7, 5113), (chunkX13, chunkY13, 1213)] 192 chunkX14 chunkY14 619 = true := by
  decide +kernel
private theorem chunkKill14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX14 chunkY14 619 → False := by
  apply chunk_sound C [(chunkX6, chunkY6, 1759), (chunkX7, chunkY7, 5113), (chunkX13, chunkY13, 1213)] ?_ 192 chunkX14 chunkY14 619 chunkChecked14
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill6 C
  · exact chunkKill7 C
  · exact chunkKill13 C

-- Chunk 15: 327 search states, depth 20.
private def chunkX15 : List ℕ := [127, 37, 19, 11, 3]
private def chunkY15 : List ℕ := [1279, 739, 439, 109, 73, 43, 31, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked15 : chunkSearch [] 192 chunkX15 chunkY15 1627 = true := by
  decide +kernel
private theorem chunkKill15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX15 chunkY15 1627 → False := by
  apply chunk_sound C [] ?_ 192 chunkX15 chunkY15 1627 chunkChecked15
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 16: 464 search states, depth 43.
private def chunkX16 : List ℕ := [19, 11, 3]
private def chunkY16 : List ℕ := [31, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked16 : chunkSearch [(chunkX15, chunkY15, 1627)] 192 chunkX16 chunkY16 37 = true := by
  decide +kernel
private theorem chunkKill16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX16 chunkY16 37 → False := by
  apply chunk_sound C [(chunkX15, chunkY15, 1627)] ?_ 192 chunkX16 chunkY16 37 chunkChecked16
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill15 C

-- Chunk 17: 333 search states, depth 29.
private def chunkX17 : List ℕ := [524287, 262111, 131071, 12703, 8191, 1951, 397, 199, 127, 61, 43, 31, 11, 3]
private def chunkY17 : List ℕ := [699007, 524221, 249727, 16381, 15607, 5503, 487, 19, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked17 : chunkSearch [] 192 chunkX17 chunkY17 1048573 = true := by
  decide +kernel
private theorem chunkKill17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX17 chunkY17 1048573 → False := by
  apply chunk_sound C [] ?_ 192 chunkX17 chunkY17 1048573 chunkChecked17
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 18: 353 search states, depth 23.
private def chunkX18 : List ℕ := [131071, 12703, 8191, 1951, 397, 199, 127, 61, 43, 31, 11, 3]
private def chunkY18 : List ℕ := [249727, 16381, 15607, 5503, 487, 19, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked18 : chunkSearch [(chunkX17, chunkY17, 1048573)] 192 chunkX18 chunkY18 262111 = true := by
  decide +kernel
private theorem chunkKill18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX18 chunkY18 262111 → False := by
  apply chunk_sound C [(chunkX17, chunkY17, 1048573)] ?_ 192 chunkX18 chunkY18 262111 chunkChecked18
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill17 C

-- Chunk 19: 408 search states, depth 28.
private def chunkX19 : List ℕ := [12703, 8191, 1951, 397, 199, 127, 61, 43, 31, 11, 3]
private def chunkY19 : List ℕ := [16381, 15607, 5503, 487, 19, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked19 : chunkSearch [(chunkX18, chunkY18, 262111)] 192 chunkX19 chunkY19 131071 = true := by
  decide +kernel
private theorem chunkKill19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX19 chunkY19 131071 → False := by
  apply chunk_sound C [(chunkX18, chunkY18, 262111)] ?_ 192 chunkX19 chunkY19 131071 chunkChecked19
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill18 C

-- Chunk 20: 314 search states, depth 29.
private def chunkX20 : List ℕ := [8191, 1951, 397, 199, 127, 61, 43, 31, 11, 3]
private def chunkY20 : List ℕ := [12703, 5503, 487, 19, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked20 : chunkSearch [] 192 chunkX20 chunkY20 15607 = true := by
  decide +kernel
private theorem chunkKill20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX20 chunkY20 15607 → False := by
  apply chunk_sound C [] ?_ 192 chunkX20 chunkY20 15607 chunkChecked20
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 21: 296 search states, depth 28.
private def chunkX21 : List ℕ := [199, 127, 61, 43, 31, 11, 3]
private def chunkY21 : List ℕ := [19, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked21 : chunkSearch [(chunkX19, chunkY19, 131071), (chunkX20, chunkY20, 15607)] 192 chunkX21 chunkY21 397 = true := by
  decide +kernel
private theorem chunkKill21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX21 chunkY21 397 → False := by
  apply chunk_sound C [(chunkX19, chunkY19, 131071), (chunkX20, chunkY20, 15607)] ?_ 192 chunkX21 chunkY21 397 chunkChecked21
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill19 C
  · exact chunkKill20 C

-- Chunk 22: 425 search states, depth 41.
private def chunkX22 : List ℕ := [11, 3]
private def chunkY22 : List ℕ := [5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked22 : chunkSearch [(chunkX5, chunkY5, 607), (chunkX14, chunkY14, 619), (chunkX16, chunkY16, 37), (chunkX21, chunkY21, 397)] 192 chunkX22 chunkY22 19 = true := by
  decide +kernel
private theorem chunkKill22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX22 chunkY22 19 → False := by
  apply chunk_sound C [(chunkX5, chunkY5, 607), (chunkX14, chunkY14, 619), (chunkX16, chunkY16, 37), (chunkX21, chunkY21, 397)] ?_ 192 chunkX22 chunkY22 19 chunkChecked22
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill5 C
  · exact chunkKill14 C
  · exact chunkKill16 C
  · exact chunkKill21 C

-- Chunk 23: 331 search states, depth 32.
private def chunkX23 : List ℕ := [487, 367, 61, 37, 31, 23, 19, 3]
private def chunkY23 : List ℕ := [739, 733, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked23 : chunkSearch [] 192 chunkX23 chunkY23 1279 = true := by
  decide +kernel
private theorem chunkKill23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX23 chunkY23 1279 → False := by
  apply chunk_sound C [] ?_ 192 chunkX23 chunkY23 1279 chunkChecked23
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 24: 287 search states, depth 20.
private def chunkX24 : List ℕ := [131071, 8191, 739, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY24 : List ℕ := [31231, 16381, 1951, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked24 : chunkSearch [] 192 chunkX24 chunkY24 262111 = true := by
  decide +kernel
private theorem chunkKill24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX24 chunkY24 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX24 chunkY24 262111 chunkChecked24
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 25: 321 search states, depth 35.
private def chunkX25 : List ℕ := [216967, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY25 : List ℕ := [262111, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked25 : chunkSearch [] 192 chunkX25 chunkY25 499423 = true := by
  decide +kernel
private theorem chunkKill25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX25 chunkY25 499423 → False := by
  apply chunk_sound C [] ?_ 192 chunkX25 chunkY25 499423 chunkChecked25
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 26: 345 search states, depth 29.
private def chunkX26 : List ℕ := [524287, 262111, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY26 : List ℕ := [1048573, 867871, 524221, 499423, 378583, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked26 : chunkSearch [] 192 chunkX26 chunkY26 2619391 = true := by
  decide +kernel
private theorem chunkKill26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX26 chunkY26 2619391 → False := by
  apply chunk_sound C [] ?_ 192 chunkX26 chunkY26 2619391 chunkChecked26
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 27: 263 search states, depth 35.
private def chunkX27 : List ℕ := [262111, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY27 : List ℕ := [499423, 378583, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked27 : chunkSearch [(chunkX26, chunkY26, 2619391)] 192 chunkX27 chunkY27 524221 = true := by
  decide +kernel
private theorem chunkKill27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX27 chunkY27 524221 → False := by
  apply chunk_sound C [(chunkX26, chunkY26, 2619391)] ?_ 192 chunkX27 chunkY27 524221 chunkChecked27
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill26 C

-- Chunk 28: 355 search states, depth 29.
private def chunkX28 : List ℕ := [83820511, 63926143, 4194271, 2619391, 1048447, 867871, 524287, 499423, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY28 : List ℕ := [33554167, 16777183, 6942967, 2096893, 1048573, 378583, 262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked28 : chunkSearch [] 192 chunkX28 chunkY28 1777399807 = true := by
  decide +kernel
private theorem chunkKill28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX28 chunkY28 1777399807 → False := by
  apply chunk_sound C [] ?_ 192 chunkX28 chunkY28 1777399807 chunkChecked28
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 29: 374 search states, depth 21.
private def chunkX29 : List ℕ := [1048447, 867871, 524287, 499423, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY29 : List ℕ := [2096893, 1048573, 378583, 262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked29 : chunkSearch [(chunkX28, chunkY28, 1777399807)] 192 chunkX29 chunkY29 2619391 = true := by
  decide +kernel
private theorem chunkKill29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX29 chunkY29 2619391 → False := by
  apply chunk_sound C [(chunkX28, chunkY28, 1777399807)] ?_ 192 chunkX29 chunkY29 2619391 chunkChecked29
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill28 C

-- Chunk 30: 352 search states, depth 38.
private def chunkX30 : List ℕ := [1048573, 867871, 524287, 499423, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY30 : List ℕ := [1048447, 378583, 262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked30 : chunkSearch [] 192 chunkX30 chunkY30 2619391 = true := by
  decide +kernel
private theorem chunkKill30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX30 chunkY30 2619391 → False := by
  apply chunk_sound C [] ?_ 192 chunkX30 chunkY30 2619391 chunkChecked30
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 31: 301 search states, depth 40.
private def chunkX31 : List ℕ := [867871, 524287, 499423, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY31 : List ℕ := [378583, 262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked31 : chunkSearch [(chunkX29, chunkY29, 2619391), (chunkX30, chunkY30, 2619391)] 192 chunkX31 chunkY31 1048447 = true := by
  decide +kernel
private theorem chunkKill31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX31 chunkY31 1048447 → False := by
  apply chunk_sound C [(chunkX29, chunkY29, 2619391), (chunkX30, chunkY30, 2619391)] ?_ 192 chunkX31 chunkY31 1048447 chunkChecked31
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill29 C
  · exact chunkKill30 C

-- Chunk 32: 266 search states, depth 25.
private def chunkX32 : List ℕ := [10477567, 4194271, 2096893, 1048573, 1048447, 524287, 499423, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY32 : List ℕ := [20955133, 6057343, 3471487, 2619391, 867871, 378583, 262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked32 : chunkSearch [] 192 chunkX32 chunkY32 33554167 = true := by
  decide +kernel
private theorem chunkKill32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX32 chunkY32 33554167 → False := by
  apply chunk_sound C [] ?_ 192 chunkX32 chunkY32 33554167 chunkChecked32
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 33: 349 search states, depth 21.
private def chunkX33 : List ℕ := [1048573, 1048447, 524287, 499423, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY33 : List ℕ := [867871, 378583, 262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked33 : chunkSearch [(chunkX32, chunkY32, 33554167)] 192 chunkX33 chunkY33 2096893 = true := by
  decide +kernel
private theorem chunkKill33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX33 chunkY33 2096893 → False := by
  apply chunk_sound C [(chunkX32, chunkY32, 33554167)] ?_ 192 chunkX33 chunkY33 2096893 chunkChecked33
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill32 C

-- Chunk 34: 287 search states, depth 20.
private def chunkX34 : List ℕ := [524287, 499423, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY34 : List ℕ := [867871, 378583, 262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked34 : chunkSearch [(chunkX33, chunkY33, 2096893)] 192 chunkX34 chunkY34 1048447 = true := by
  decide +kernel
private theorem chunkKill34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX34 chunkY34 1048447 → False := by
  apply chunk_sound C [(chunkX33, chunkY33, 2096893)] ?_ 192 chunkX34 chunkY34 1048447 chunkChecked34
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill33 C

-- Chunk 35: 396 search states, depth 19.
private def chunkX35 : List ℕ := [524287, 131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY35 : List ℕ := [499423, 378583, 262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked35 : chunkSearch [] 192 chunkX35 chunkY35 867871 = true := by
  decide +kernel
private theorem chunkKill35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX35 chunkY35 867871 → False := by
  apply chunk_sound C [] ?_ 192 chunkX35 chunkY35 867871 chunkChecked35
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 36: 412 search states, depth 29.
private def chunkX36 : List ℕ := [131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY36 : List ℕ := [262111, 216967, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked36 : chunkSearch [(chunkX31, chunkY31, 1048447), (chunkX34, chunkY34, 1048447), (chunkX35, chunkY35, 867871)] 192 chunkX36 chunkY36 378583 = true := by
  decide +kernel
private theorem chunkKill36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX36 chunkY36 378583 → False := by
  apply chunk_sound C [(chunkX31, chunkY31, 1048447), (chunkX34, chunkY34, 1048447), (chunkX35, chunkY35, 867871)] ?_ 192 chunkX36 chunkY36 378583 chunkChecked36
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill31 C
  · exact chunkKill34 C
  · exact chunkKill35 C

-- Chunk 37: 253 search states, depth 32.
private def chunkX37 : List ℕ := [131071, 15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY37 : List ℕ := [40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked37 : chunkSearch [(chunkX25, chunkY25, 499423), (chunkX27, chunkY27, 524221), (chunkX36, chunkY36, 378583)] 192 chunkX37 chunkY37 216967 = true := by
  decide +kernel
private theorem chunkKill37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX37 chunkY37 216967 → False := by
  apply chunk_sound C [(chunkX25, chunkY25, 499423), (chunkX27, chunkY27, 524221), (chunkX36, chunkY36, 378583)] ?_ 192 chunkX37 chunkY37 216967 chunkChecked37
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill25 C
  · exact chunkKill27 C
  · exact chunkKill36 C

-- Chunk 38: 357 search states, depth 20.
private def chunkX38 : List ℕ := [15607, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY38 : List ℕ := [216967, 131071, 40927, 16381, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked38 : chunkSearch [] 192 chunkX38 chunkY38 262111 = true := by
  decide +kernel
private theorem chunkKill38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX38 chunkY38 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX38 chunkY38 262111 chunkChecked38
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 39: 258 search states, depth 20.
private def chunkX39 : List ℕ := [131071, 16381, 8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY39 : List ℕ := [216967, 40927, 15607, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked39 : chunkSearch [] 192 chunkX39 chunkY39 249727 = true := by
  decide +kernel
private theorem chunkKill39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX39 chunkY39 249727 → False := by
  apply chunk_sound C [] ?_ 192 chunkX39 chunkY39 249727 chunkChecked39
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 40: 396 search states, depth 26.
private def chunkX40 : List ℕ := [8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY40 : List ℕ := [15607, 2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked40 : chunkSearch [(chunkX39, chunkY39, 249727)] 192 chunkX40 chunkY40 16381 = true := by
  decide +kernel
private theorem chunkKill40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX40 chunkY40 16381 → False := by
  apply chunk_sound C [(chunkX39, chunkY39, 249727)] ?_ 192 chunkX40 chunkY40 16381 chunkChecked40
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill39 C

-- Chunk 41: 263 search states, depth 39.
private def chunkX41 : List ℕ := [1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY41 : List ℕ := [2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked41 : chunkSearch [(chunkX37, chunkY37, 216967), (chunkX38, chunkY38, 262111), (chunkX40, chunkY40, 16381)] 192 chunkX41 chunkY41 8191 = true := by
  decide +kernel
private theorem chunkKill41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX41 chunkY41 8191 → False := by
  apply chunk_sound C [(chunkX37, chunkY37, 216967), (chunkX38, chunkY38, 262111), (chunkX40, chunkY40, 16381)] ?_ 192 chunkX41 chunkY41 8191 chunkChecked41
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill37 C
  · exact chunkKill38 C
  · exact chunkKill40 C

-- Chunk 42: 253 search states, depth 33.
private def chunkX42 : List ℕ := [499711, 8191, 5113, 2557, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY42 : List ℕ := [378361, 357703, 262111, 216967, 131071, 72223, 40903, 31231, 16381, 4513, 1951, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked42 : chunkSearch [] 192 chunkX42 chunkY42 524287 = true := by
  decide +kernel
private theorem chunkKill42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX42 chunkY42 524287 → False := by
  apply chunk_sound C [] ?_ 192 chunkX42 chunkY42 524287 chunkChecked42
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 43: 255 search states, depth 25.
private def chunkX43 : List ℕ := [867871, 524287, 8191, 5113, 2557, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY43 : List ℕ := [499711, 378361, 357703, 262111, 216967, 131071, 72223, 40903, 31231, 16381, 4513, 1951, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked43 : chunkSearch [] 192 chunkX43 chunkY43 1048447 = true := by
  decide +kernel
private theorem chunkKill43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX43 chunkY43 1048447 → False := by
  apply chunk_sound C [] ?_ 192 chunkX43 chunkY43 1048447 chunkChecked43
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 44: 314 search states, depth 33.
private def chunkX44 : List ℕ := [1048447, 524287, 8191, 5113, 2557, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY44 : List ℕ := [867871, 499711, 378361, 357703, 262111, 216967, 131071, 72223, 40903, 31231, 16381, 4513, 1951, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked44 : chunkSearch [] 192 chunkX44 chunkY44 1048573 = true := by
  decide +kernel
private theorem chunkKill44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX44 chunkY44 1048573 → False := by
  apply chunk_sound C [] ?_ 192 chunkX44 chunkY44 1048573 chunkChecked44
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 45: 290 search states, depth 30.
private def chunkX45 : List ℕ := [8191, 5113, 2557, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY45 : List ℕ := [262111, 216967, 131071, 72223, 40903, 31231, 16381, 4513, 1951, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked45 : chunkSearch [(chunkX42, chunkY42, 524287), (chunkX43, chunkY43, 1048447), (chunkX44, chunkY44, 1048573)] 192 chunkX45 chunkY45 357703 = true := by
  decide +kernel
private theorem chunkKill45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX45 chunkY45 357703 → False := by
  apply chunk_sound C [(chunkX42, chunkY42, 524287), (chunkX43, chunkY43, 1048447), (chunkX44, chunkY44, 1048573)] ?_ 192 chunkX45 chunkY45 357703 chunkChecked45
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill42 C
  · exact chunkKill43 C
  · exact chunkKill44 C

-- Chunk 46: 263 search states, depth 56.
private def chunkX46 : List ℕ := [2557, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY46 : List ℕ := [4513, 1951, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked46 : chunkSearch [(chunkX45, chunkY45, 357703)] 192 chunkX46 chunkY46 5113 = true := by
  decide +kernel
private theorem chunkKill46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX46 chunkY46 5113 → False := by
  apply chunk_sound C [(chunkX45, chunkY45, 357703)] ?_ 192 chunkX46 chunkY46 5113 chunkChecked46
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill45 C

-- Chunk 47: 342 search states, depth 32.
private def chunkX47 : List ℕ := [367, 61, 37, 31, 23, 19, 3]
private def chunkY47 : List ℕ := [487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked47 : chunkSearch [(chunkX24, chunkY24, 262111), (chunkX41, chunkY41, 8191), (chunkX46, chunkY46, 5113)] 192 chunkX47 chunkY47 733 = true := by
  decide +kernel
private theorem chunkKill47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX47 chunkY47 733 → False := by
  apply chunk_sound C [(chunkX24, chunkY24, 262111), (chunkX41, chunkY41, 8191), (chunkX46, chunkY46, 5113)] ?_ 192 chunkX47 chunkY47 733 chunkChecked47
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill24 C
  · exact chunkKill41 C
  · exact chunkKill46 C

-- Chunk 48: 259 search states, depth 33.
private def chunkX48 : List ℕ := [61, 37, 31, 23, 19, 3]
private def chunkY48 : List ℕ := [127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked48 : chunkSearch [(chunkX23, chunkY23, 1279), (chunkX47, chunkY47, 733)] 192 chunkX48 chunkY48 229 = true := by
  decide +kernel
private theorem chunkKill48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX48 chunkY48 229 → False := by
  apply chunk_sound C [(chunkX23, chunkY23, 1279), (chunkX47, chunkY47, 733)] ?_ 192 chunkX48 chunkY48 229 chunkChecked48
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill23 C
  · exact chunkKill47 C

-- Chunk 49: 266 search states, depth 22.
private def chunkX49 : List ℕ := [2851, 127, 73, 37, 31, 23, 19, 3]
private def chunkY49 : List ℕ := [22807, 20479, 18541, 10159, 9343, 8191, 5839, 5701, 5119, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked49 : chunkSearch [] 192 chunkX49 chunkY49 40639 = true := by
  decide +kernel
private theorem chunkKill49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX49 chunkY49 40639 → False := by
  apply chunk_sound C [] ?_ 192 chunkX49 chunkY49 40639 chunkChecked49
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 50: 293 search states, depth 33.
private def chunkX50 : List ℕ := [524287, 429823, 131071, 7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY50 : List ℕ := [1310719, 1048573, 1015423, 235519, 149503, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked50 : chunkSearch [] 192 chunkX50 chunkY50 3438583 = true := by
  decide +kernel
private theorem chunkKill50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX50 chunkY50 3438583 → False := by
  apply chunk_sound C [] ?_ 192 chunkX50 chunkY50 3438583 chunkChecked50
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 51: 305 search states, depth 27.
private def chunkX51 : List ℕ := [1048573, 1015423, 524287, 131071, 7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY51 : List ℕ := [1074559, 942079, 741679, 429823, 235519, 149503, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked51 : chunkSearch [] 192 chunkX51 chunkY51 1310719 = true := by
  decide +kernel
private theorem chunkKill51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX51 chunkY51 1310719 → False := by
  apply chunk_sound C [] ?_ 192 chunkX51 chunkY51 1310719 chunkChecked51
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 52: 310 search states, depth 18.
private def chunkX52 : List ℕ := [1310719, 1015423, 524287, 131071, 7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY52 : List ℕ := [1074559, 1048573, 942079, 741679, 429823, 235519, 149503, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked52 : chunkSearch [] 192 chunkX52 chunkY52 2991103 = true := by
  decide +kernel
private theorem chunkKill52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX52 chunkY52 2991103 → False := by
  apply chunk_sound C [] ?_ 192 chunkX52 chunkY52 2991103 chunkChecked52
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 53: 438 search states, depth 35.
private def chunkX53 : List ℕ := [1015423, 524287, 131071, 7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY53 : List ℕ := [942079, 741679, 429823, 235519, 149503, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked53 : chunkSearch [(chunkX51, chunkY51, 1310719), (chunkX52, chunkY52, 2991103)] 192 chunkX53 chunkY53 1048573 = true := by
  decide +kernel
private theorem chunkKill53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX53 chunkY53 1048573 → False := by
  apply chunk_sound C [(chunkX51, chunkY51, 1310719), (chunkX52, chunkY52, 2991103)] ?_ 192 chunkX53 chunkY53 1048573 chunkChecked53
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill51 C
  · exact chunkKill52 C

-- Chunk 54: 253 search states, depth 19.
private def chunkX54 : List ℕ := [1310719, 1048573, 524287, 131071, 7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY54 : List ℕ := [1158217, 1074559, 1015423, 942079, 741679, 429823, 235519, 149503, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked54 : chunkSearch [] 192 chunkX54 chunkY54 2991103 = true := by
  decide +kernel
private theorem chunkKill54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX54 chunkY54 2991103 → False := by
  apply chunk_sound C [] ?_ 192 chunkX54 chunkY54 2991103 chunkChecked54
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 55: 416 search states, depth 25.
private def chunkX55 : List ℕ := [524287, 131071, 7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY55 : List ℕ := [1015423, 942079, 741679, 429823, 235519, 149503, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked55 : chunkSearch [(chunkX54, chunkY54, 2991103)] 192 chunkX55 chunkY55 1048573 = true := by
  decide +kernel
private theorem chunkKill55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX55 chunkY55 1048573 → False := by
  apply chunk_sound C [(chunkX54, chunkY54, 2991103)] ?_ 192 chunkX55 chunkY55 1048573 chunkChecked55
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill54 C

-- Chunk 56: 338 search states, depth 32.
private def chunkX56 : List ℕ := [524287, 131071, 7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY56 : List ℕ := [429823, 235519, 149503, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked56 : chunkSearch [(chunkX53, chunkY53, 1048573), (chunkX55, chunkY55, 1048573)] 192 chunkX56 chunkY56 741679 = true := by
  decide +kernel
private theorem chunkKill56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX56 chunkY56 741679 → False := by
  apply chunk_sound C [(chunkX53, chunkY53, 1048573), (chunkX55, chunkY55, 1048573)] ?_ 192 chunkX56 chunkY56 741679 chunkChecked56
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill53 C
  · exact chunkKill55 C

-- Chunk 57: 424 search states, depth 24.
private def chunkX57 : List ℕ := [131071, 7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY57 : List ℕ := [235519, 149503, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked57 : chunkSearch [(chunkX50, chunkY50, 3438583), (chunkX56, chunkY56, 741679)] 192 chunkX57 chunkY57 429823 = true := by
  decide +kernel
private theorem chunkKill57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX57 chunkY57 429823 → False := by
  apply chunk_sound C [(chunkX50, chunkY50, 3438583), (chunkX56, chunkY56, 741679)] ?_ 192 chunkX57 chunkY57 429823 chunkChecked57
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill50 C
  · exact chunkKill56 C

-- Chunk 58: 458 search states, depth 25.
private def chunkX58 : List ℕ := [7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY58 : List ℕ := [131071, 94207, 81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked58 : chunkSearch [] 192 chunkX58 chunkY58 149503 = true := by
  decide +kernel
private theorem chunkKill58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX58 chunkY58 149503 → False := by
  apply chunk_sound C [] ?_ 192 chunkX58 chunkY58 149503 chunkChecked58
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 59: 266 search states, depth 34.
private def chunkX59 : List ℕ := [7933, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY59 : List ℕ := [81919, 74167, 63463, 40639, 29209, 26863, 20479, 18541, 10159, 9343, 8191, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked59 : chunkSearch [(chunkX57, chunkY57, 429823), (chunkX58, chunkY58, 149503)] 192 chunkX59 chunkY59 94207 = true := by
  decide +kernel
private theorem chunkKill59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX59 chunkY59 94207 → False := by
  apply chunk_sound C [(chunkX57, chunkY57, 429823), (chunkX58, chunkY58, 149503)] ?_ 192 chunkX59 chunkY59 94207 chunkChecked59
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill57 C
  · exact chunkKill58 C

-- Chunk 60: 309 search states, depth 32.
private def chunkX60 : List ℕ := [16777183, 1048447, 524287, 74167, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY60 : List ℕ := [379735039, 272934559, 241172479, 60293119, 14598559, 5077759, 2096893, 2031103, 1310719, 1048573, 942079, 912409, 262111, 235519, 163819, 131071, 126943, 94207, 81919, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked60 : chunkSearch [] 192 chunkX60 chunkY60 519962623 = true := by
  decide +kernel
private theorem chunkKill60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX60 chunkY60 519962623 → False := by
  apply chunk_sound C [] ?_ 192 chunkX60 chunkY60 519962623 chunkChecked60
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 61: 281 search states, depth 48.
private def chunkX61 : List ℕ := [524287, 74167, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY61 : List ℕ := [942079, 912409, 262111, 235519, 163819, 131071, 126943, 94207, 81919, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked61 : chunkSearch [(chunkX60, chunkY60, 519962623)] 192 chunkX61 chunkY61 1048447 = true := by
  decide +kernel
private theorem chunkKill61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX61 chunkY61 1048447 → False := by
  apply chunk_sound C [(chunkX60, chunkY60, 519962623)] ?_ 192 chunkX61 chunkY61 1048447 chunkChecked61
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill60 C

-- Chunk 62: 285 search states, depth 41.
private def chunkX62 : List ℕ := [262111, 81919, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY62 : List ℕ := [2031103, 655351, 524287, 524221, 429823, 149503, 131071, 126943, 94207, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked62 : chunkSearch [] 192 chunkX62 chunkY62 2991103 = true := by
  decide +kernel
private theorem chunkKill62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX62 chunkY62 2991103 → False := by
  apply chunk_sound C [] ?_ 192 chunkX62 chunkY62 2991103 chunkChecked62
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 63: 290 search states, depth 21.
private def chunkX63 : List ℕ := [655351, 524287, 81919, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY63 : List ℕ := [2031103, 1048573, 1048447, 429823, 262111, 149503, 131071, 126943, 94207, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked63 : chunkSearch [] 192 chunkX63 chunkY63 2991103 = true := by
  decide +kernel
private theorem chunkKill63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX63 chunkY63 2991103 → False := by
  apply chunk_sound C [] ?_ 192 chunkX63 chunkY63 2991103 chunkChecked63
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 64: 254 search states, depth 26.
private def chunkX64 : List ℕ := [167770111, 23928823, 2991103, 1048573, 1048447, 524287, 81919, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY64 : List ℕ := [38273023, 37067647, 11960173, 2096893, 2031103, 655351, 429823, 262111, 149503, 131071, 126943, 94207, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked64 : chunkSearch [] 192 chunkX64 chunkY64 519962623 = true := by
  decide +kernel
private theorem chunkKill64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX64 chunkY64 519962623 → False := by
  apply chunk_sound C [] ?_ 192 chunkX64 chunkY64 519962623 chunkChecked64
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 65: 279 search states, depth 30.
private def chunkX65 : List ℕ := [2031103, 1048447, 524287, 81919, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY65 : List ℕ := [1048573, 655351, 429823, 262111, 149503, 131071, 126943, 94207, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked65 : chunkSearch [] 192 chunkX65 chunkY65 2096893 = true := by
  decide +kernel
private theorem chunkKill65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX65 chunkY65 2096893 → False := by
  apply chunk_sound C [] ?_ 192 chunkX65 chunkY65 2096893 chunkChecked65
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 66: 298 search states, depth 33.
private def chunkX66 : List ℕ := [1048447, 524287, 81919, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY66 : List ℕ := [655351, 429823, 262111, 149503, 131071, 126943, 94207, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked66 : chunkSearch [(chunkX64, chunkY64, 519962623), (chunkX65, chunkY65, 2096893)] 192 chunkX66 chunkY66 1048573 = true := by
  decide +kernel
private theorem chunkKill66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX66 chunkY66 1048573 → False := by
  apply chunk_sound C [(chunkX64, chunkY64, 519962623), (chunkX65, chunkY65, 2096893)] ?_ 192 chunkX66 chunkY66 1048573 chunkChecked66
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill64 C
  · exact chunkKill65 C

-- Chunk 67: 273 search states, depth 28.
private def chunkX67 : List ℕ := [655351, 81919, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY67 : List ℕ := [524287, 429823, 262111, 149503, 131071, 126943, 94207, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked67 : chunkSearch [] 192 chunkX67 chunkY67 1048447 = true := by
  decide +kernel
private theorem chunkKill67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX67 chunkY67 1048447 → False := by
  apply chunk_sound C [] ?_ 192 chunkX67 chunkY67 1048447 chunkChecked67
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 68: 255 search states, depth 29.
private def chunkX68 : List ℕ := [81919, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY68 : List ℕ := [429823, 262111, 149503, 131071, 126943, 94207, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked68 : chunkSearch [(chunkX63, chunkY63, 2991103), (chunkX66, chunkY66, 1048573), (chunkX67, chunkY67, 1048447)] 192 chunkX68 chunkY68 524287 = true := by
  decide +kernel
private theorem chunkKill68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX68 chunkY68 524287 → False := by
  apply chunk_sound C [(chunkX63, chunkY63, 2991103), (chunkX66, chunkY66, 1048573), (chunkX67, chunkY67, 1048447)] ?_ 192 chunkX68 chunkY68 524287 chunkChecked68
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill63 C
  · exact chunkKill66 C
  · exact chunkKill67 C

-- Chunk 69: 263 search states, depth 35.
private def chunkX69 : List ℕ := [23928577, 524287, 262111, 94207, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY69 : List ℕ := [37067647, 20968879, 16777183, 16121887, 10403839, 10076179, 5077759, 2031103, 1310719, 1048573, 741679, 524221, 163819, 149503, 131071, 126943, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked69 : chunkSearch [] 192 chunkX69 chunkY69 38273023 = true := by
  decide +kernel
private theorem chunkKill69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX69 chunkY69 38273023 → False := by
  apply chunk_sound C [] ?_ 192 chunkX69 chunkY69 38273023 chunkChecked69
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 70: 360 search states, depth 32.
private def chunkX70 : List ℕ := [524287, 262111, 94207, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY70 : List ℕ := [16121887, 10403839, 10076179, 5077759, 2031103, 1310719, 1048573, 741679, 524221, 163819, 149503, 131071, 126943, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked70 : chunkSearch [(chunkX69, chunkY69, 38273023)] 192 chunkX70 chunkY70 16777183 = true := by
  decide +kernel
private theorem chunkKill70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX70 chunkY70 16777183 → False := by
  apply chunk_sound C [(chunkX69, chunkY69, 38273023)] ?_ 192 chunkX70 chunkY70 16777183 chunkChecked70
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill69 C

-- Chunk 71: 460 search states, depth 52.
private def chunkX71 : List ℕ := [262111, 94207, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY71 : List ℕ := [163819, 149503, 131071, 126943, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked71 : chunkSearch [(chunkX70, chunkY70, 16777183)] 192 chunkX71 chunkY71 524221 = true := by
  decide +kernel
private theorem chunkKill71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX71 chunkY71 524221 → False := by
  apply chunk_sound C [(chunkX70, chunkY70, 16777183)] ?_ 192 chunkX71 chunkY71 524221 chunkChecked71
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill70 C

-- Chunk 72: 255 search states, depth 24.
private def chunkX72 : List ℕ := [741679, 524287, 94207, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY72 : List ℕ := [262111, 163819, 149503, 131071, 126943, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked72 : chunkSearch [] 192 chunkX72 chunkY72 1048447 = true := by
  decide +kernel
private theorem chunkKill72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX72 chunkY72 1048447 → False := by
  apply chunk_sound C [] ?_ 192 chunkX72 chunkY72 1048447 chunkChecked72
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 73: 268 search states, depth 24.
private def chunkX73 : List ℕ := [1048573, 1048447, 524287, 94207, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY73 : List ℕ := [741679, 262111, 163819, 149503, 131071, 126943, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked73 : chunkSearch [] 192 chunkX73 chunkY73 1310719 = true := by
  decide +kernel
private theorem chunkKill73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX73 chunkY73 1310719 → False := by
  apply chunk_sound C [] ?_ 192 chunkX73 chunkY73 1310719 chunkChecked73
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 74: 279 search states, depth 23.
private def chunkX74 : List ℕ := [94207, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY74 : List ℕ := [262111, 163819, 149503, 131071, 126943, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked74 : chunkSearch [(chunkX72, chunkY72, 1048447), (chunkX73, chunkY73, 1310719)] 192 chunkX74 chunkY74 524287 = true := by
  decide +kernel
private theorem chunkKill74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX74 chunkY74 524287 → False := by
  apply chunk_sound C [(chunkX72, chunkY72, 1048447), (chunkX73, chunkY73, 1310719)] ?_ 192 chunkX74 chunkY74 524287 chunkChecked74
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill72 C
  · exact chunkKill73 C

-- Chunk 75: 290 search states, depth 38.
private def chunkX75 : List ℕ := [1310719, 131071, 126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY75 : List ℕ := [4194271, 2991103, 1074559, 1048447, 942079, 741679, 524287, 429823, 262111, 235519, 163819, 149503, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked75 : chunkSearch [] 192 chunkX75 chunkY75 10485751 = true := by
  decide +kernel
private theorem chunkKill75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX75 chunkY75 10485751 → False := by
  apply chunk_sound C [] ?_ 192 chunkX75 chunkY75 10485751 chunkChecked75
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 76: 366 search states, depth 20.
private def chunkX76 : List ℕ := [131071, 126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY76 : List ℕ := [1310719, 1074559, 1048447, 942079, 741679, 524287, 429823, 262111, 235519, 163819, 149503, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked76 : chunkSearch [] 192 chunkX76 chunkY76 2621119 = true := by
  decide +kernel
private theorem chunkKill76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX76 chunkY76 2621119 → False := by
  apply chunk_sound C [] ?_ 192 chunkX76 chunkY76 2621119 chunkChecked76
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 77: 257 search states, depth 22.
private def chunkX77 : List ℕ := [1048447, 149503, 126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY77 : List ℕ := [1310719, 942079, 524287, 262111, 235519, 163819, 131071, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked77 : chunkSearch [] 192 chunkX77 chunkY77 2096893 = true := by
  decide +kernel
private theorem chunkKill77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX77 chunkY77 2096893 → False := by
  apply chunk_sound C [] ?_ 192 chunkX77 chunkY77 2096893 chunkChecked77
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 78: 294 search states, depth 27.
private def chunkX78 : List ℕ := [429823, 262111, 126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY78 : List ℕ := [235519, 163819, 149503, 131071, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked78 : chunkSearch [] 192 chunkX78 chunkY78 524221 = true := by
  decide +kernel
private theorem chunkKill78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX78 chunkY78 524221 → False := by
  apply chunk_sound C [] ?_ 192 chunkX78 chunkY78 524221 chunkChecked78
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 79: 251 search states, depth 26.
private def chunkX79 : List ℕ := [524287, 524221, 262111, 126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY79 : List ℕ := [1074559, 1048573, 942079, 741679, 429823, 235519, 163819, 149503, 131071, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked79 : chunkSearch [] 192 chunkX79 chunkY79 1074559 = true := by
  decide +kernel
private theorem chunkKill79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX79 chunkY79 1074559 → False := by
  apply chunk_sound C [] ?_ 192 chunkX79 chunkY79 1074559 chunkChecked79
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 80: 316 search states, depth 25.
private def chunkX80 : List ℕ := [262111, 126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY80 : List ℕ := [429823, 235519, 163819, 149503, 131071, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked80 : chunkSearch [(chunkX79, chunkY79, 1074559)] 192 chunkX80 chunkY80 524221 = true := by
  decide +kernel
private theorem chunkKill80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX80 chunkY80 524221 → False := by
  apply chunk_sound C [(chunkX79, chunkY79, 1074559)] ?_ 192 chunkX80 chunkY80 524221 chunkChecked80
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill79 C

-- Chunk 81: 257 search states, depth 17.
private def chunkX81 : List ℕ := [524287, 126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY81 : List ℕ := [429823, 262111, 235519, 163819, 149503, 131071, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked81 : chunkSearch [] 192 chunkX81 chunkY81 741679 = true := by
  decide +kernel
private theorem chunkKill81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX81 chunkY81 741679 → False := by
  apply chunk_sound C [] ?_ 192 chunkX81 chunkY81 741679 chunkChecked81
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 82: 337 search states, depth 24.
private def chunkX82 : List ℕ := [126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY82 : List ℕ := [163819, 149503, 131071, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked82 : chunkSearch [(chunkX78, chunkY78, 524221), (chunkX80, chunkY80, 524221), (chunkX81, chunkY81, 741679)] 192 chunkX82 chunkY82 235519 = true := by
  decide +kernel
private theorem chunkKill82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX82 chunkY82 235519 → False := by
  apply chunk_sound C [(chunkX78, chunkY78, 524221), (chunkX80, chunkY80, 524221), (chunkX81, chunkY81, 741679)] ?_ 192 chunkX82 chunkY82 235519 chunkChecked82
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill78 C
  · exact chunkKill80 C
  · exact chunkKill81 C

-- Chunk 83: 299 search states, depth 35.
private def chunkX83 : List ℕ := [126943, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY83 : List ℕ := [131071, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked83 : chunkSearch [(chunkX77, chunkY77, 2096893), (chunkX82, chunkY82, 235519)] 192 chunkX83 chunkY83 149503 = true := by
  decide +kernel
private theorem chunkKill83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX83 chunkY83 149503 → False := by
  apply chunk_sound C [(chunkX77, chunkY77, 2096893), (chunkX82, chunkY82, 235519)] ?_ 192 chunkX83 chunkY83 149503 chunkChecked83
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill77 C
  · exact chunkKill82 C

-- Chunk 84: 339 search states, depth 27.
private def chunkX84 : List ℕ := [16121887, 524287, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY84 : List ℕ := [14598559, 12058531, 11960239, 10403839, 10076179, 5077759, 4194271, 2991103, 2990059, 2621119, 2031103, 1310719, 1048573, 1048447, 942079, 912409, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked84 : chunkSearch [] 192 chunkX84 chunkY84 16777183 = true := by
  decide +kernel
private theorem chunkKill84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX84 chunkY84 16777183 → False := by
  apply chunk_sound C [] ?_ 192 chunkX84 chunkY84 16777183 chunkChecked84
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 85: 400 search states, depth 28.
private def chunkX85 : List ℕ := [524287, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY85 : List ℕ := [11960239, 10403839, 10076179, 5077759, 4194271, 2991103, 2990059, 2621119, 2031103, 1310719, 1048573, 1048447, 942079, 912409, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked85 : chunkSearch [(chunkX84, chunkY84, 16777183)] 192 chunkX85 chunkY85 12058531 = true := by
  decide +kernel
private theorem chunkKill85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX85 chunkY85 12058531 → False := by
  apply chunk_sound C [(chunkX84, chunkY84, 16777183)] ?_ 192 chunkX85 chunkY85 12058531 chunkChecked85
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill84 C

-- Chunk 86: 390 search states, depth 36.
private def chunkX86 : List ℕ := [524287, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY86 : List ℕ := [10076179, 5077759, 4194271, 2991103, 2990059, 2621119, 2031103, 1310719, 1048573, 1048447, 942079, 912409, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked86 : chunkSearch [(chunkX85, chunkY85, 12058531)] 192 chunkX86 chunkY86 10403839 = true := by
  decide +kernel
private theorem chunkKill86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX86 chunkY86 10403839 → False := by
  apply chunk_sound C [(chunkX85, chunkY85, 12058531)] ?_ 192 chunkX86 chunkY86 10403839 chunkChecked86
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill85 C

-- Chunk 87: 293 search states, depth 39.
private def chunkX87 : List ℕ := [4194271, 1310719, 1048447, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY87 : List ℕ := [2991103, 2096893, 2031103, 942079, 912409, 524287, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked87 : chunkSearch [] 192 chunkX87 chunkY87 10485751 = true := by
  decide +kernel
private theorem chunkKill87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX87 chunkY87 10485751 → False := by
  apply chunk_sound C [] ?_ 192 chunkX87 chunkY87 10485751 chunkChecked87
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 88: 288 search states, depth 30.
private def chunkX88 : List ℕ := [2096893, 2031103, 1048447, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY88 : List ℕ := [4194271, 2991103, 2990059, 1310719, 942079, 912409, 524287, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked88 : chunkSearch [] 192 chunkX88 chunkY88 10403839 = true := by
  decide +kernel
private theorem chunkKill88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX88 chunkY88 10403839 → False := by
  apply chunk_sound C [] ?_ 192 chunkX88 chunkY88 10403839 chunkChecked88
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 89: 368 search states, depth 26.
private def chunkX89 : List ℕ := [2031103, 1048447, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY89 : List ℕ := [2096893, 1310719, 942079, 912409, 524287, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked89 : chunkSearch [] 192 chunkX89 chunkY89 2990059 = true := by
  decide +kernel
private theorem chunkKill89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX89 chunkY89 2990059 → False := by
  apply chunk_sound C [] ?_ 192 chunkX89 chunkY89 2990059 chunkChecked89
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 90: 413 search states, depth 38.
private def chunkX90 : List ℕ := [2096893, 1048447, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY90 : List ℕ := [2990059, 2031103, 1310719, 942079, 912409, 524287, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked90 : chunkSearch [] 192 chunkX90 chunkY90 2991103 = true := by
  decide +kernel
private theorem chunkKill90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX90 chunkY90 2991103 → False := by
  apply chunk_sound C [] ?_ 192 chunkX90 chunkY90 2991103 chunkChecked90
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 91: 256 search states, depth 19.
private def chunkX91 : List ℕ := [1048447, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY91 : List ℕ := [2096893, 2031103, 1310719, 942079, 912409, 524287, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked91 : chunkSearch [] 192 chunkX91 chunkY91 2990059 = true := by
  decide +kernel
private theorem chunkKill91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX91 chunkY91 2990059 → False := by
  apply chunk_sound C [] ?_ 192 chunkX91 chunkY91 2990059 chunkChecked91
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 92: 338 search states, depth 33.
private def chunkX92 : List ℕ := [1048447, 149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY92 : List ℕ := [942079, 912409, 524287, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked92 : chunkSearch [(chunkX87, chunkY87, 10485751), (chunkX88, chunkY88, 10403839), (chunkX89, chunkY89, 2990059), (chunkX90, chunkY90, 2991103), (chunkX91, chunkY91, 2990059)] 192 chunkX92 chunkY92 1310719 = true := by
  decide +kernel
private theorem chunkKill92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX92 chunkY92 1310719 → False := by
  apply chunk_sound C [(chunkX87, chunkY87, 10485751), (chunkX88, chunkY88, 10403839), (chunkX89, chunkY89, 2990059), (chunkX90, chunkY90, 2991103), (chunkX91, chunkY91, 2990059)] ?_ 192 chunkX92 chunkY92 1310719 chunkChecked92
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill87 C
  · exact chunkKill88 C
  · exact chunkKill89 C
  · exact chunkKill90 C
  · exact chunkKill91 C

-- Chunk 93: 418 search states, depth 21.
private def chunkX93 : List ℕ := [149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY93 : List ℕ := [1048447, 942079, 912409, 524287, 262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked93 : chunkSearch [] 192 chunkX93 chunkY93 1310719 = true := by
  decide +kernel
private theorem chunkKill93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX93 chunkY93 1310719 → False := by
  apply chunk_sound C [] ?_ 192 chunkX93 chunkY93 1310719 chunkChecked93
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 94: 298 search states, depth 44.
private def chunkX94 : List ℕ := [149503, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY94 : List ℕ := [262111, 235519, 163819, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked94 : chunkSearch [(chunkX86, chunkY86, 10403839), (chunkX92, chunkY92, 1310719), (chunkX93, chunkY93, 1310719)] 192 chunkX94 chunkY94 524287 = true := by
  decide +kernel
private theorem chunkKill94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX94 chunkY94 524287 → False := by
  apply chunk_sound C [(chunkX86, chunkY86, 10403839), (chunkX92, chunkY92, 1310719), (chunkX93, chunkY93, 1310719)] ?_ 192 chunkX94 chunkY94 524287 chunkChecked94
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill86 C
  · exact chunkKill92 C
  · exact chunkKill93 C

-- Chunk 95: 324 search states, depth 21.
private def chunkX95 : List ℕ := [33554167, 4194271, 2031103, 524287, 163819, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY95 : List ℕ := [38273023, 16777183, 16248823, 2991103, 1048573, 429823, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked95 : chunkSearch [] 192 chunkX95 chunkY95 241141567 = true := by
  decide +kernel
private theorem chunkKill95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX95 chunkY95 241141567 → False := by
  apply chunk_sound C [] ?_ 192 chunkX95 chunkY95 241141567 chunkChecked95
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 96: 321 search states, depth 20.
private def chunkX96 : List ℕ := [524287, 163819, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY96 : List ℕ := [2031103, 1048573, 429823, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked96 : chunkSearch [] 192 chunkX96 chunkY96 2991103 = true := by
  decide +kernel
private theorem chunkKill96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX96 chunkY96 2991103 → False := by
  apply chunk_sound C [] ?_ 192 chunkX96 chunkY96 2991103 chunkChecked96
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 97: 338 search states, depth 31.
private def chunkX97 : List ℕ := [163819, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY97 : List ℕ := [149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked97 : chunkSearch [(chunkX95, chunkY95, 241141567), (chunkX96, chunkY96, 2991103)] 192 chunkX97 chunkY97 429823 = true := by
  decide +kernel
private theorem chunkKill97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX97 chunkY97 429823 → False := by
  apply chunk_sound C [(chunkX95, chunkY95, 241141567), (chunkX96, chunkY96, 2991103)] ?_ 192 chunkX97 chunkY97 429823 chunkChecked97
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill95 C
  · exact chunkKill96 C

-- Chunk 98: 256 search states, depth 28.
private def chunkX98 : List ℕ := [4194271, 2096893, 1048573, 1048447, 524287, 235519, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY98 : List ℕ := [532610821, 519962623, 303792127, 73556113, 38273023, 37067647, 33554167, 16121887, 2031103, 262111, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked98 : chunkSearch [] 192 chunkX98 chunkY98 612366631 = true := by
  decide +kernel
private theorem chunkKill98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX98 chunkY98 612366631 → False := by
  apply chunk_sound C [] ?_ 192 chunkX98 chunkY98 612366631 chunkChecked98
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 99: 386 search states, depth 30.
private def chunkX99 : List ℕ := [1048447, 524287, 235519, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY99 : List ℕ := [262111, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked99 : chunkSearch [(chunkX98, chunkY98, 612366631)] 192 chunkX99 chunkY99 1048573 = true := by
  decide +kernel
private theorem chunkKill99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX99 chunkY99 1048573 → False := by
  apply chunk_sound C [(chunkX98, chunkY98, 612366631)] ?_ 192 chunkX99 chunkY99 1048573 chunkChecked99
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill98 C

-- Chunk 100: 264 search states, depth 24.
private def chunkX100 : List ℕ := [524221, 429823, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY100 : List ℕ := [2031103, 1310719, 524287, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked100 : chunkSearch [] 192 chunkX100 chunkY100 3438583 = true := by
  decide +kernel
private theorem chunkKill100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX100 chunkY100 3438583 → False := by
  apply chunk_sound C [] ?_ 192 chunkX100 chunkY100 3438583 chunkChecked100
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 101: 304 search states, depth 24.
private def chunkX101 : List ℕ := [2031103, 524287, 429823, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY101 : List ℕ := [4194271, 3438583, 1310719, 1048573, 524221, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked101 : chunkSearch [] 192 chunkX101 chunkY101 8596459 = true := by
  decide +kernel
private theorem chunkKill101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX101 chunkY101 8596459 → False := by
  apply chunk_sound C [] ?_ 192 chunkX101 chunkY101 8596459 chunkChecked101
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 102: 306 search states, depth 34.
private def chunkX102 : List ℕ := [4194271, 3438583, 524287, 429823, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY102 : List ℕ := [10076179, 5077759, 2031103, 1310719, 1048573, 524221, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked102 : chunkSearch [] 192 chunkX102 chunkY102 10403839 = true := by
  decide +kernel
private theorem chunkKill102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX102 chunkY102 10403839 → False := by
  apply chunk_sound C [] ?_ 192 chunkX102 chunkY102 10403839 chunkChecked102
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 103: 304 search states, depth 21.
private def chunkX103 : List ℕ := [524287, 429823, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY103 : List ℕ := [3438583, 2031103, 1310719, 1048573, 524221, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked103 : chunkSearch [] 192 chunkX103 chunkY103 4194271 = true := by
  decide +kernel
private theorem chunkKill103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX103 chunkY103 4194271 → False := by
  apply chunk_sound C [] ?_ 192 chunkX103 chunkY103 4194271 chunkChecked103
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 104: 343 search states, depth 32.
private def chunkX104 : List ℕ := [429823, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY104 : List ℕ := [524221, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked104 : chunkSearch [(chunkX101, chunkY101, 8596459), (chunkX102, chunkY102, 10403839), (chunkX103, chunkY103, 4194271)] 192 chunkX104 chunkY104 524287 = true := by
  decide +kernel
private theorem chunkKill104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX104 chunkY104 524287 → False := by
  apply chunk_sound C [(chunkX101, chunkY101, 8596459), (chunkX102, chunkY102, 10403839), (chunkX103, chunkY103, 4194271)] ?_ 192 chunkX104 chunkY104 524287 chunkChecked104
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill101 C
  · exact chunkKill102 C
  · exact chunkKill103 C

-- Chunk 105: 269 search states, depth 21.
private def chunkX105 : List ℕ := [67108351, 29197087, 912409, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY105 : List ℕ := [303792127, 38273023, 33292033, 16777183, 4194271, 1048573, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked105 : chunkSearch [] 192 chunkX105 chunkY105 536866807 = true := by
  decide +kernel
private theorem chunkKill105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX105 chunkY105 536866807 → False := by
  apply chunk_sound C [] ?_ 192 chunkX105 chunkY105 536866807 chunkChecked105
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 106: 279 search states, depth 38.
private def chunkX106 : List ℕ := [942079, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY106 : List ℕ := [16121887, 4194271, 2031103, 1048573, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked106 : chunkSearch [] 192 chunkX106 chunkY106 16777183 = true := by
  decide +kernel
private theorem chunkKill106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX106 chunkY106 16777183 → False := by
  apply chunk_sound C [] ?_ 192 chunkX106 chunkY106 16777183 chunkChecked106
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 107: 414 search states, depth 36.
private def chunkX107 : List ℕ := [10403839, 1048573, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY107 : List ℕ := [10076179, 5077759, 4194271, 2991103, 2031103, 1310719, 1074559, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked107 : chunkSearch [] 192 chunkX107 chunkY107 12058531 = true := by
  decide +kernel
private theorem chunkKill107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX107 chunkY107 12058531 → False := by
  apply chunk_sound C [] ?_ 192 chunkX107 chunkY107 12058531 chunkChecked107
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 108: 264 search states, depth 18.
private def chunkX108 : List ℕ := [16121887, 1048573, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY108 : List ℕ := [14598559, 12058531, 10403839, 10076179, 5077759, 4194271, 2991103, 2031103, 1310719, 1074559, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked108 : chunkSearch [] 192 chunkX108 chunkY108 30146329 = true := by
  decide +kernel
private theorem chunkKill108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX108 chunkY108 30146329 → False := by
  apply chunk_sound C [] ?_ 192 chunkX108 chunkY108 30146329 chunkChecked108
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 109: 317 search states, depth 21.
private def chunkX109 : List ℕ := [1048573, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY109 : List ℕ := [30146329, 29911039, 16121887, 14598559, 12058531, 10403839, 10076179, 5077759, 4194271, 2991103, 2031103, 1310719, 1074559, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked109 : chunkSearch [] 192 chunkX109 chunkY109 33292033 = true := by
  decide +kernel
private theorem chunkKill109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX109 chunkY109 33292033 → False := by
  apply chunk_sound C [] ?_ 192 chunkX109 chunkY109 33292033 chunkChecked109
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 110: 262 search states, depth 32.
private def chunkX110 : List ℕ := [1048573, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY110 : List ℕ := [10403839, 10076179, 5077759, 4194271, 2991103, 2031103, 1310719, 1074559, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked110 : chunkSearch [(chunkX108, chunkY108, 30146329), (chunkX109, chunkY109, 33292033)] 192 chunkX110 chunkY110 12058531 = true := by
  decide +kernel
private theorem chunkKill110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX110 chunkY110 12058531 → False := by
  apply chunk_sound C [(chunkX108, chunkY108, 30146329), (chunkX109, chunkY109, 33292033)] ?_ 192 chunkX110 chunkY110 12058531 chunkChecked110
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill108 C
  · exact chunkKill109 C

-- Chunk 111: 407 search states, depth 46.
private def chunkX111 : List ℕ := [10485751, 4194271, 1310719, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY111 : List ℕ := [16777183, 16121887, 2991103, 2031103, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked111 : chunkSearch [] 192 chunkX111 chunkY111 33554167 = true := by
  decide +kernel
private theorem chunkKill111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX111 chunkY111 33554167 → False := by
  apply chunk_sound C [] ?_ 192 chunkX111 chunkY111 33554167 chunkChecked111
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 112: 295 search states, depth 24.
private def chunkX112 : List ℕ := [48228331, 33554167, 32243773, 16121887, 4194271, 1310719, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY112 : List ℕ := [38273023, 16777183, 10485751, 2991103, 2031103, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked112 : chunkSearch [] 192 chunkX112 chunkY112 1073733343 = true := by
  decide +kernel
private theorem chunkKill112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX112 chunkY112 1073733343 → False := by
  apply chunk_sound C [] ?_ 192 chunkX112 chunkY112 1073733343 chunkChecked112
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 113: 332 search states, depth 26.
private def chunkX113 : List ℕ := [4194271, 1310719, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY113 : List ℕ := [16121887, 10485751, 2991103, 2031103, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked113 : chunkSearch [] 192 chunkX113 chunkY113 16777183 = true := by
  decide +kernel
private theorem chunkKill113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX113 chunkY113 16777183 → False := by
  apply chunk_sound C [] ?_ 192 chunkX113 chunkY113 16777183 chunkChecked113
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 114: 335 search states, depth 19.
private def chunkX114 : List ℕ := [10485751, 1310719, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY114 : List ℕ := [12058531, 4194271, 2991103, 2031103, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked114 : chunkSearch [] 192 chunkX114 chunkY114 16121887 = true := by
  decide +kernel
private theorem chunkKill114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX114 chunkY114 16121887 → False := by
  apply chunk_sound C [] ?_ 192 chunkX114 chunkY114 16121887 chunkChecked114
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 115: 273 search states, depth 17.
private def chunkX115 : List ℕ := [1310719, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY115 : List ℕ := [10485751, 4194271, 2991103, 2031103, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked115 : chunkSearch [] 192 chunkX115 chunkY115 12058531 = true := by
  decide +kernel
private theorem chunkKill115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX115 chunkY115 12058531 → False := by
  apply chunk_sound C [] ?_ 192 chunkX115 chunkY115 12058531 chunkChecked115
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 116: 270 search states, depth 29.
private def chunkX116 : List ℕ := [1310719, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY116 : List ℕ := [2991103, 2031103, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked116 : chunkSearch [(chunkX111, chunkY111, 33554167), (chunkX112, chunkY112, 1073733343), (chunkX113, chunkY113, 16777183), (chunkX114, chunkY114, 16121887), (chunkX115, chunkY115, 12058531)] 192 chunkX116 chunkY116 4194271 = true := by
  decide +kernel
private theorem chunkKill116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX116 chunkY116 4194271 → False := by
  apply chunk_sound C [(chunkX111, chunkY111, 33554167), (chunkX112, chunkY112, 1073733343), (chunkX113, chunkY113, 16777183), (chunkX114, chunkY114, 16121887), (chunkX115, chunkY115, 12058531)] ?_ 192 chunkX116 chunkY116 4194271 chunkChecked116
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill111 C
  · exact chunkKill112 C
  · exact chunkKill113 C
  · exact chunkKill114 C
  · exact chunkKill115 C

-- Chunk 117: 347 search states, depth 27.
private def chunkX117 : List ℕ := [2991103, 2031103, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY117 : List ℕ := [1310719, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked117 : chunkSearch [] 192 chunkX117 chunkY117 4194271 = true := by
  decide +kernel
private theorem chunkKill117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX117 chunkY117 4194271 → False := by
  apply chunk_sound C [] ?_ 192 chunkX117 chunkY117 4194271 chunkChecked117
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 118: 398 search states, depth 17.
private def chunkX118 : List ℕ := [4194271, 2031103, 524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY118 : List ℕ := [2991103, 1310719, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked118 : chunkSearch [] 192 chunkX118 chunkY118 10403839 = true := by
  decide +kernel
private theorem chunkKill118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX118 chunkY118 10403839 → False := by
  apply chunk_sound C [] ?_ 192 chunkX118 chunkY118 10403839 chunkChecked118
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 119: 354 search states, depth 19.
private def chunkX119 : List ℕ := [524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY119 : List ℕ := [2031103, 1310719, 1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked119 : chunkSearch [] 192 chunkX119 chunkY119 2991103 = true := by
  decide +kernel
private theorem chunkKill119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX119 chunkY119 2991103 → False := by
  apply chunk_sound C [] ?_ 192 chunkX119 chunkY119 2991103 chunkChecked119
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 120: 328 search states, depth 34.
private def chunkX120 : List ℕ := [524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY120 : List ℕ := [1074559, 1048573, 942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked120 : chunkSearch [(chunkX116, chunkY116, 4194271), (chunkX117, chunkY117, 4194271), (chunkX118, chunkY118, 10403839), (chunkX119, chunkY119, 2991103)] 192 chunkX120 chunkY120 1310719 = true := by
  decide +kernel
private theorem chunkKill120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX120 chunkY120 1310719 → False := by
  apply chunk_sound C [(chunkX116, chunkY116, 4194271), (chunkX117, chunkY117, 4194271), (chunkX118, chunkY118, 10403839), (chunkX119, chunkY119, 2991103)] ?_ 192 chunkX120 chunkY120 1310719 chunkChecked120
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill116 C
  · exact chunkKill117 C
  · exact chunkKill118 C
  · exact chunkKill119 C

-- Chunk 121: 251 search states, depth 29.
private def chunkX121 : List ℕ := [524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY121 : List ℕ := [942079, 912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked121 : chunkSearch [(chunkX107, chunkY107, 12058531), (chunkX110, chunkY110, 12058531), (chunkX120, chunkY120, 1310719)] 192 chunkX121 chunkY121 942079 = true := by
  decide +kernel
private theorem chunkKill121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX121 chunkY121 942079 → False := by
  apply chunk_sound C [(chunkX107, chunkY107, 12058531), (chunkX110, chunkY110, 12058531), (chunkX120, chunkY120, 1310719)] ?_ 192 chunkX121 chunkY121 942079 chunkChecked121
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill107 C
  · exact chunkKill110 C
  · exact chunkKill120 C

-- Chunk 122: 333 search states, depth 21.
private def chunkX122 : List ℕ := [524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY122 : List ℕ := [524287, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked122 : chunkSearch [] 192 chunkX122 chunkY122 741679 = true := by
  decide +kernel
private theorem chunkKill122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX122 chunkY122 741679 → False := by
  apply chunk_sound C [] ?_ 192 chunkX122 chunkY122 741679 chunkChecked122
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 123: 318 search states, depth 23.
private def chunkX123 : List ℕ := [741679, 524287, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY123 : List ℕ := [524221, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked123 : chunkSearch [] 192 chunkX123 chunkY123 1048573 = true := by
  decide +kernel
private theorem chunkKill123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX123 chunkY123 1048573 → False := by
  apply chunk_sound C [] ?_ 192 chunkX123 chunkY123 1048573 chunkChecked123
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 124: 314 search states, depth 20.
private def chunkX124 : List ℕ := [2031103, 1310719, 1048573, 524287, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY124 : List ℕ := [1074559, 942079, 912409, 741679, 524221, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked124 : chunkSearch [] 192 chunkX124 chunkY124 2991103 = true := by
  decide +kernel
private theorem chunkKill124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX124 chunkY124 2991103 → False := by
  apply chunk_sound C [] ?_ 192 chunkX124 chunkY124 2991103 chunkChecked124
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 125: 348 search states, depth 22.
private def chunkX125 : List ℕ := [1048573, 524287, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY125 : List ℕ := [942079, 912409, 741679, 524221, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked125 : chunkSearch [(chunkX124, chunkY124, 2991103)] 192 chunkX125 chunkY125 1074559 = true := by
  decide +kernel
private theorem chunkKill125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX125 chunkY125 1074559 → False := by
  apply chunk_sound C [(chunkX124, chunkY124, 2991103)] ?_ 192 chunkX125 chunkY125 1074559 chunkChecked125
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill124 C

-- Chunk 126: 297 search states, depth 20.
private def chunkX126 : List ℕ := [524287, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY126 : List ℕ := [912409, 741679, 524221, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked126 : chunkSearch [(chunkX125, chunkY125, 1074559)] 192 chunkX126 chunkY126 942079 = true := by
  decide +kernel
private theorem chunkKill126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX126 chunkY126 942079 → False := by
  apply chunk_sound C [(chunkX125, chunkY125, 1074559)] ?_ 192 chunkX126 chunkY126 942079 chunkChecked126
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill125 C

-- Chunk 127: 332 search states, depth 37.
private def chunkX127 : List ℕ := [262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY127 : List ℕ := [429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked127 : chunkSearch [(chunkX105, chunkY105, 536866807), (chunkX106, chunkY106, 16777183), (chunkX121, chunkY121, 942079), (chunkX122, chunkY122, 741679), (chunkX123, chunkY123, 1048573), (chunkX126, chunkY126, 942079)] 192 chunkX127 chunkY127 524221 = true := by
  decide +kernel
private theorem chunkKill127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX127 chunkY127 524221 → False := by
  apply chunk_sound C [(chunkX105, chunkY105, 536866807), (chunkX106, chunkY106, 16777183), (chunkX121, chunkY121, 942079), (chunkX122, chunkY122, 741679), (chunkX123, chunkY123, 1048573), (chunkX126, chunkY126, 942079)] ?_ 192 chunkX127 chunkY127 524221 chunkChecked127
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill105 C
  · exact chunkKill106 C
  · exact chunkKill121 C
  · exact chunkKill122 C
  · exact chunkKill123 C
  · exact chunkKill126 C

-- Chunk 128: 395 search states, depth 20.
private def chunkX128 : List ℕ := [1048573, 1048447, 524287, 429823, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY128 : List ℕ := [262111, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked128 : chunkSearch [] 192 chunkX128 chunkY128 1310719 = true := by
  decide +kernel
private theorem chunkKill128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX128 chunkY128 1310719 → False := by
  apply chunk_sound C [] ?_ 192 chunkX128 chunkY128 1310719 chunkChecked128
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 129: 373 search states, depth 18.
private def chunkX129 : List ℕ := [524287, 429823, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY129 : List ℕ := [262111, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked129 : chunkSearch [(chunkX128, chunkY128, 1310719)] 192 chunkX129 chunkY129 1048447 = true := by
  decide +kernel
private theorem chunkKill129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX129 chunkY129 1048447 → False := by
  apply chunk_sound C [(chunkX128, chunkY128, 1310719)] ?_ 192 chunkX129 chunkY129 1048447 chunkChecked129
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill128 C

-- Chunk 130: 333 search states, depth 15.
private def chunkX130 : List ℕ := [1048447, 524287, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY130 : List ℕ := [942079, 912409, 741679, 429823, 262111, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked130 : chunkSearch [] 192 chunkX130 chunkY130 1048573 = true := by
  decide +kernel
private theorem chunkKill130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX130 chunkY130 1048573 → False := by
  apply chunk_sound C [] ?_ 192 chunkX130 chunkY130 1048573 chunkChecked130
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 131: 474 search states, depth 21.
private def chunkX131 : List ℕ := [524287, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY131 : List ℕ := [429823, 262111, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked131 : chunkSearch [(chunkX130, chunkY130, 1048573)] 192 chunkX131 chunkY131 741679 = true := by
  decide +kernel
private theorem chunkKill131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX131 chunkY131 741679 → False := by
  apply chunk_sound C [(chunkX130, chunkY130, 1048573)] ?_ 192 chunkX131 chunkY131 741679 chunkChecked131
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill130 C

-- Chunk 132: 352 search states, depth 33.
private def chunkX132 : List ℕ := [131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY132 : List ℕ := [235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked132 : chunkSearch [(chunkX100, chunkY100, 3438583), (chunkX104, chunkY104, 524287), (chunkX127, chunkY127, 524221), (chunkX129, chunkY129, 1048447), (chunkX131, chunkY131, 741679)] 192 chunkX132 chunkY132 262111 = true := by
  decide +kernel
private theorem chunkKill132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX132 chunkY132 262111 → False := by
  apply chunk_sound C [(chunkX100, chunkY100, 3438583), (chunkX104, chunkY104, 524287), (chunkX127, chunkY127, 524221), (chunkX129, chunkY129, 1048447), (chunkX131, chunkY131, 741679)] ?_ 192 chunkX132 chunkY132 262111 chunkChecked132
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill100 C
  · exact chunkKill104 C
  · exact chunkKill127 C
  · exact chunkKill129 C
  · exact chunkKill131 C

-- Chunk 133: 263 search states, depth 19.
private def chunkX133 : List ℕ := [1048573, 524287, 524221, 262111, 149503, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY133 : List ℕ := [942079, 912409, 235519, 163819, 131071, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked133 : chunkSearch [] 192 chunkX133 chunkY133 1310719 = true := by
  decide +kernel
private theorem chunkKill133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX133 chunkY133 1310719 → False := by
  apply chunk_sound C [] ?_ 192 chunkX133 chunkY133 1310719 chunkChecked133
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 134: 352 search states, depth 28.
private def chunkX134 : List ℕ := [524287, 524221, 262111, 149503, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY134 : List ℕ := [235519, 163819, 131071, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked134 : chunkSearch [(chunkX133, chunkY133, 1310719)] 192 chunkX134 chunkY134 912409 = true := by
  decide +kernel
private theorem chunkKill134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX134 chunkY134 912409 → False := by
  apply chunk_sound C [(chunkX133, chunkY133, 1310719)] ?_ 192 chunkX134 chunkY134 912409 chunkChecked134
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill133 C

-- Chunk 135: 254 search states, depth 21.
private def chunkX135 : List ℕ := [262111, 149503, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY135 : List ℕ := [235519, 163819, 131071, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked135 : chunkSearch [(chunkX134, chunkY134, 912409)] 192 chunkX135 chunkY135 524221 = true := by
  decide +kernel
private theorem chunkKill135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX135 chunkY135 524221 → False := by
  apply chunk_sound C [(chunkX134, chunkY134, 912409)] ?_ 192 chunkX135 chunkY135 524221 chunkChecked135
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill134 C

-- Chunk 136: 251 search states, depth 19.
private def chunkX136 : List ℕ := [524287, 149503, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY136 : List ℕ := [262111, 235519, 163819, 131071, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked136 : chunkSearch [] 192 chunkX136 chunkY136 912409 = true := by
  decide +kernel
private theorem chunkKill136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX136 chunkY136 912409 → False := by
  apply chunk_sound C [] ?_ 192 chunkX136 chunkY136 912409 chunkChecked136
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 137: 270 search states, depth 21.
private def chunkX137 : List ℕ := [262111, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY137 : List ℕ := [235519, 163819, 149503, 131071, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked137 : chunkSearch [] 192 chunkX137 chunkY137 429823 = true := by
  decide +kernel
private theorem chunkKill137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX137 chunkY137 429823 → False := by
  apply chunk_sound C [] ?_ 192 chunkX137 chunkY137 429823 chunkChecked137
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 138: 473 search states, depth 27.
private def chunkX138 : List ℕ := [8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY138 : List ℕ := [131071, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked138 : chunkSearch [(chunkX135, chunkY135, 524221), (chunkX136, chunkY136, 912409), (chunkX137, chunkY137, 429823)] 192 chunkX138 chunkY138 149503 = true := by
  decide +kernel
private theorem chunkKill138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX138 chunkY138 149503 → False := by
  apply chunk_sound C [(chunkX135, chunkY135, 524221), (chunkX136, chunkY136, 912409), (chunkX137, chunkY137, 429823)] ?_ 192 chunkX138 chunkY138 149503 chunkChecked138
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill135 C
  · exact chunkKill136 C
  · exact chunkKill137 C

-- Chunk 139: 270 search states, depth 33.
private def chunkX139 : List ℕ := [8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY139 : List ℕ := [94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked139 : chunkSearch [(chunkX75, chunkY75, 10485751), (chunkX76, chunkY76, 2621119), (chunkX83, chunkY83, 149503), (chunkX94, chunkY94, 524287), (chunkX97, chunkY97, 429823), (chunkX99, chunkY99, 1048573), (chunkX132, chunkY132, 262111), (chunkX138, chunkY138, 149503)] 192 chunkX139 chunkY139 126943 = true := by
  decide +kernel
private theorem chunkKill139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX139 chunkY139 126943 → False := by
  apply chunk_sound C [(chunkX75, chunkY75, 10485751), (chunkX76, chunkY76, 2621119), (chunkX83, chunkY83, 149503), (chunkX94, chunkY94, 524287), (chunkX97, chunkY97, 429823), (chunkX99, chunkY99, 1048573), (chunkX132, chunkY132, 262111), (chunkX138, chunkY138, 149503)] ?_ 192 chunkX139 chunkY139 126943 chunkChecked139
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill75 C
  · exact chunkKill76 C
  · exact chunkKill83 C
  · exact chunkKill94 C
  · exact chunkKill97 C
  · exact chunkKill99 C
  · exact chunkKill132 C
  · exact chunkKill138 C

-- Chunk 140: 439 search states, depth 41.
private def chunkX140 : List ℕ := [8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY140 : List ℕ := [40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked140 : chunkSearch [(chunkX61, chunkY61, 1048447), (chunkX62, chunkY62, 2991103), (chunkX68, chunkY68, 524287), (chunkX71, chunkY71, 524221), (chunkX74, chunkY74, 524287), (chunkX139, chunkY139, 126943)] 192 chunkX140 chunkY140 74167 = true := by
  decide +kernel
private theorem chunkKill140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX140 chunkY140 74167 → False := by
  apply chunk_sound C [(chunkX61, chunkY61, 1048447), (chunkX62, chunkY62, 2991103), (chunkX68, chunkY68, 524287), (chunkX71, chunkY71, 524221), (chunkX74, chunkY74, 524287), (chunkX139, chunkY139, 126943)] ?_ 192 chunkX140 chunkY140 74167 chunkChecked140
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill61 C
  · exact chunkKill62 C
  · exact chunkKill68 C
  · exact chunkKill71 C
  · exact chunkKill74 C
  · exact chunkKill139 C

-- Chunk 141: 341 search states, depth 40.
private def chunkX141 : List ℕ := [4194271, 655351, 524287, 131071, 126943, 81919, 9343, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY141 : List ℕ := [5242807, 3438223, 2991103, 1048573, 94207, 40639, 29209, 20479, 10159, 8191, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked141 : chunkSearch [] 192 chunkX141 chunkY141 16248703 = true := by
  decide +kernel
private theorem chunkKill141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX141 chunkY141 16248703 → False := by
  apply chunk_sound C [] ?_ 192 chunkX141 chunkY141 16248703 chunkChecked141
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 142: 398 search states, depth 31.
private def chunkX142 : List ℕ := [5242807, 655351, 524287, 131071, 126943, 81919, 9343, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY142 : List ℕ := [4194271, 3438223, 2991103, 1048573, 94207, 40639, 29209, 20479, 10159, 8191, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked142 : chunkSearch [] 192 chunkX142 chunkY142 10485613 = true := by
  decide +kernel
private theorem chunkKill142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX142 chunkY142 10485613 → False := by
  apply chunk_sound C [] ?_ 192 chunkX142 chunkY142 10485613 chunkChecked142
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 143: 330 search states, depth 41.
private def chunkX143 : List ℕ := [655351, 524287, 131071, 126943, 81919, 9343, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY143 : List ℕ := [2991103, 1048573, 94207, 40639, 29209, 20479, 10159, 8191, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked143 : chunkSearch [(chunkX141, chunkY141, 16248703), (chunkX142, chunkY142, 10485613)] 192 chunkX143 chunkY143 3438223 = true := by
  decide +kernel
private theorem chunkKill143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX143 chunkY143 3438223 → False := by
  apply chunk_sound C [(chunkX141, chunkY141, 16248703), (chunkX142, chunkY142, 10485613)] ?_ 192 chunkX143 chunkY143 3438223 chunkChecked143
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill141 C
  · exact chunkKill142 C

-- Chunk 144: 306 search states, depth 26.
private def chunkX144 : List ℕ := [81919, 9343, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY144 : List ℕ := [94207, 40639, 29209, 20479, 10159, 8191, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked144 : chunkSearch [(chunkX143, chunkY143, 3438223)] 192 chunkX144 chunkY144 126943 = true := by
  decide +kernel
private theorem chunkKill144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX144 chunkY144 126943 → False := by
  apply chunk_sound C [(chunkX143, chunkY143, 3438223)] ?_ 192 chunkX144 chunkY144 126943 chunkChecked144
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill143 C

-- Chunk 145: 252 search states, depth 20.
private def chunkX145 : List ℕ := [94207, 9343, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY145 : List ℕ := [81919, 40639, 29209, 20479, 10159, 8191, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked145 : chunkSearch [] 192 chunkX145 chunkY145 126943 = true := by
  decide +kernel
private theorem chunkKill145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX145 chunkY145 126943 → False := by
  apply chunk_sound C [] ?_ 192 chunkX145 chunkY145 126943 chunkChecked145
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 146: 332 search states, depth 31.
private def chunkX146 : List ℕ := [9343, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY146 : List ℕ := [40639, 29209, 20479, 10159, 8191, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked146 : chunkSearch [(chunkX144, chunkY144, 126943), (chunkX145, chunkY145, 126943)] 192 chunkX146 chunkY146 81919 = true := by
  decide +kernel
private theorem chunkKill146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX146 chunkY146 81919 → False := by
  apply chunk_sound C [(chunkX144, chunkY144, 126943), (chunkX145, chunkY145, 126943)] ?_ 192 chunkX146 chunkY146 81919 chunkChecked146
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill144 C
  · exact chunkKill145 C

-- Chunk 147: 338 search states, depth 22.
private def chunkX147 : List ℕ := [3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY147 : List ℕ := [10159, 9343, 8191, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked147 : chunkSearch [] 192 chunkX147 chunkY147 18541 = true := by
  decide +kernel
private theorem chunkKill147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX147 chunkY147 18541 → False := by
  apply chunk_sound C [] ?_ 192 chunkX147 chunkY147 18541 chunkChecked147
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 148: 257 search states, depth 30.
private def chunkX148 : List ℕ := [3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY148 : List ℕ := [8191, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked148 : chunkSearch [(chunkX146, chunkY146, 81919), (chunkX147, chunkY147, 18541)] 192 chunkX148 chunkY148 9343 = true := by
  decide +kernel
private theorem chunkKill148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX148 chunkY148 9343 → False := by
  apply chunk_sound C [(chunkX146, chunkY146, 81919), (chunkX147, chunkY147, 18541)] ?_ 192 chunkX148 chunkY148 9343 chunkChecked148
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill146 C
  · exact chunkKill147 C

-- Chunk 149: 271 search states, depth 29.
private def chunkX149 : List ℕ := [153064063, 8126431, 2620927, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY149 : List ℕ := [260045791, 67108351, 66572383, 65011447, 38273023, 33548287, 33292033, 16252861, 12058531, 4194271, 2991103, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked149 : chunkSearch [] 192 chunkX149 chunkY149 1224512503 = true := by
  decide +kernel
private theorem chunkKill149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX149 chunkY149 1224512503 → False := by
  apply chunk_sound C [] ?_ 192 chunkX149 chunkY149 1224512503 chunkChecked149
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 150: 272 search states, depth 28.
private def chunkX150 : List ℕ := [260045791, 8126431, 2620927, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY150 : List ℕ := [153064063, 67108351, 66572383, 65011447, 38273023, 33548287, 33292033, 16252861, 12058531, 4194271, 2991103, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked150 : chunkSearch [] 192 chunkX150 chunkY150 303792127 = true := by
  decide +kernel
private theorem chunkKill150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX150 chunkY150 303792127 → False := by
  apply chunk_sound C [] ?_ 192 chunkX150 chunkY150 303792127 chunkChecked150
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 151: 312 search states, depth 23.
private def chunkX151 : List ℕ := [2620927, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY151 : List ℕ := [8126431, 4194271, 2991103, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked151 : chunkSearch [] 192 chunkX151 chunkY151 12058531 = true := by
  decide +kernel
private theorem chunkKill151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX151 chunkY151 12058531 → False := by
  apply chunk_sound C [] ?_ 192 chunkX151 chunkY151 12058531 chunkChecked151
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 152: 329 search states, depth 30.
private def chunkX152 : List ℕ := [8126431, 2991103, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY152 : List ℕ := [23928823, 16252861, 4194271, 2620927, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked152 : chunkSearch [] 192 chunkX152 chunkY152 33548287 = true := by
  decide +kernel
private theorem chunkKill152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX152 chunkY152 33548287 → False := by
  apply chunk_sound C [] ?_ 192 chunkX152 chunkY152 33548287 chunkChecked152
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 153: 299 search states, depth 36.
private def chunkX153 : List ℕ := [2991103, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY153 : List ℕ := [4194271, 2620927, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked153 : chunkSearch [(chunkX152, chunkY152, 33548287)] 192 chunkX153 chunkY153 8126431 = true := by
  decide +kernel
private theorem chunkKill153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX153 chunkY153 8126431 → False := by
  apply chunk_sound C [(chunkX152, chunkY152, 33548287)] ?_ 192 chunkX153 chunkY153 8126431 chunkChecked153
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill152 C

-- Chunk 154: 362 search states, depth 25.
private def chunkX154 : List ℕ := [7535167, 4194271, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY154 : List ℕ := [8126431, 5200903, 2991103, 2620927, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked154 : chunkSearch [] 192 chunkX154 chunkY154 15070333 = true := by
  decide +kernel
private theorem chunkKill154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX154 chunkY154 15070333 → False := by
  apply chunk_sound C [] ?_ 192 chunkX154 chunkY154 15070333 chunkChecked154
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 155: 279 search states, depth 25.
private def chunkX155 : List ℕ := [16252861, 8126431, 4194271, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY155 : List ℕ := [7535167, 5200903, 2991103, 2620927, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked155 : chunkSearch [] 192 chunkX155 chunkY155 33548287 = true := by
  decide +kernel
private theorem chunkKill155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX155 chunkY155 33548287 → False := by
  apply chunk_sound C [] ?_ 192 chunkX155 chunkY155 33548287 chunkChecked155
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 156: 328 search states, depth 21.
private def chunkX156 : List ℕ := [4194271, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY156 : List ℕ := [7535167, 5200903, 2991103, 2620927, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked156 : chunkSearch [(chunkX155, chunkY155, 33548287)] 192 chunkX156 chunkY156 8126431 = true := by
  decide +kernel
private theorem chunkKill156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX156 chunkY156 8126431 → False := by
  apply chunk_sound C [(chunkX155, chunkY155, 33548287)] ?_ 192 chunkX156 chunkY156 8126431 chunkChecked156
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill155 C

-- Chunk 157: 376 search states, depth 18.
private def chunkX157 : List ℕ := [8126431, 7535167, 253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY157 : List ℕ := [5200903, 4194271, 2991103, 2620927, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked157 : chunkSearch [] 192 chunkX157 chunkY157 15070333 = true := by
  decide +kernel
private theorem chunkKill157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX157 chunkY157 15070333 → False := by
  apply chunk_sound C [] ?_ 192 chunkX157 chunkY157 15070333 chunkChecked157
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 158: 351 search states, depth 18.
private def chunkX158 : List ℕ := [253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY158 : List ℕ := [5200903, 4194271, 2991103, 2620927, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked158 : chunkSearch [(chunkX157, chunkY157, 15070333)] 192 chunkX158 chunkY158 7535167 = true := by
  decide +kernel
private theorem chunkKill158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX158 chunkY158 7535167 → False := by
  apply chunk_sound C [(chunkX157, chunkY157, 15070333)] ?_ 192 chunkX158 chunkY158 7535167 chunkChecked158
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill157 C

-- Chunk 159: 495 search states, depth 38.
private def chunkX159 : List ℕ := [253951, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY159 : List ℕ := [2991103, 2620927, 524287, 507901, 470947, 429823, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked159 : chunkSearch [(chunkX154, chunkY154, 15070333), (chunkX156, chunkY156, 8126431), (chunkX158, chunkY158, 7535167)] 192 chunkX159 chunkY159 4194271 = true := by
  decide +kernel
private theorem chunkKill159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX159 chunkY159 4194271 → False := by
  apply chunk_sound C [(chunkX154, chunkY154, 15070333), (chunkX156, chunkY156, 8126431), (chunkX158, chunkY158, 7535167)] ?_ 192 chunkX159 chunkY159 4194271 chunkChecked159
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill154 C
  · exact chunkKill156 C
  · exact chunkKill158 C

-- Chunk 160: 254 search states, depth 19.
private def chunkX160 : List ℕ := [524287, 429823, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY160 : List ℕ := [8126401, 5200903, 4194271, 3438583, 2620927, 1048573, 362203, 253951, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked160 : chunkSearch [] 192 chunkX160 chunkY160 16249951 = true := by
  decide +kernel
private theorem chunkKill160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX160 chunkY160 16249951 → False := by
  apply chunk_sound C [] ?_ 192 chunkX160 chunkY160 16249951 chunkChecked160
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 161: 270 search states, depth 38.
private def chunkX161 : List ℕ := [429823, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY161 : List ℕ := [362203, 253951, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked161 : chunkSearch [(chunkX160, chunkY160, 16249951)] 192 chunkX161 chunkY161 524287 = true := by
  decide +kernel
private theorem chunkKill161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX161 chunkY161 524287 → False := by
  apply chunk_sound C [(chunkX160, chunkY160, 16249951)] ?_ 192 chunkX161 chunkY161 524287 chunkChecked161
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill160 C

-- Chunk 162: 350 search states, depth 28.
private def chunkX162 : List ℕ := [16777183, 4194271, 524287, 470947, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY162 : List ℕ := [16249951, 1048573, 574801, 429823, 362203, 253951, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked162 : chunkSearch [] 192 chunkX162 chunkY162 29198713 = true := by
  decide +kernel
private theorem chunkKill162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX162 chunkY162 29198713 → False := by
  apply chunk_sound C [] ?_ 192 chunkX162 chunkY162 29198713 chunkChecked162
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 163: 336 search states, depth 23.
private def chunkX163 : List ℕ := [4194271, 524287, 470947, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY163 : List ℕ := [1048573, 574801, 429823, 362203, 253951, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked163 : chunkSearch [(chunkX162, chunkY162, 29198713)] 192 chunkX163 chunkY163 16249951 = true := by
  decide +kernel
private theorem chunkKill163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX163 chunkY163 16249951 → False := by
  apply chunk_sound C [(chunkX162, chunkY162, 29198713)] ?_ 192 chunkX163 chunkY163 16249951 chunkChecked163
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill162 C

-- Chunk 164: 313 search states, depth 19.
private def chunkX164 : List ℕ := [524287, 470947, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY164 : List ℕ := [4194271, 1048573, 574801, 429823, 362203, 253951, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked164 : chunkSearch [] 192 chunkX164 chunkY164 8126401 = true := by
  decide +kernel
private theorem chunkKill164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX164 chunkY164 8126401 → False := by
  apply chunk_sound C [] ?_ 192 chunkX164 chunkY164 8126401 chunkChecked164
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 165: 267 search states, depth 26.
private def chunkX165 : List ℕ := [5200903, 1048573, 730111, 524287, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY165 : List ℕ := [38273023, 33548287, 23363551, 4194271, 2620927, 574801, 470947, 429823, 362203, 253951, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked165 : chunkSearch [] 192 chunkX165 chunkY165 67108351 = true := by
  decide +kernel
private theorem chunkKill165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX165 chunkY165 67108351 → False := by
  apply chunk_sound C [] ?_ 192 chunkX165 chunkY165 67108351 chunkChecked165
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 166: 346 search states, depth 38.
private def chunkX166 : List ℕ := [730111, 524287, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY166 : List ℕ := [574801, 470947, 429823, 362203, 253951, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked166 : chunkSearch [(chunkX165, chunkY165, 67108351)] 192 chunkX166 chunkY166 1048573 = true := by
  decide +kernel
private theorem chunkKill166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX166 chunkY166 1048573 → False := by
  apply chunk_sound C [(chunkX165, chunkY165, 67108351)] ?_ 192 chunkX166 chunkY166 1048573 chunkChecked166
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill165 C

-- Chunk 167: 398 search states, depth 24.
private def chunkX167 : List ℕ := [524287, 131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY167 : List ℕ := [470947, 429823, 362203, 253951, 149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked167 : chunkSearch [(chunkX166, chunkY166, 1048573)] 192 chunkX167 chunkY167 574801 = true := by
  decide +kernel
private theorem chunkKill167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX167 chunkY167 574801 → False := by
  apply chunk_sound C [(chunkX166, chunkY166, 1048573)] ?_ 192 chunkX167 chunkY167 574801 chunkChecked167
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill166 C

-- Chunk 168: 342 search states, depth 55.
private def chunkX168 : List ℕ := [131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY168 : List ℕ := [149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked168 : chunkSearch [(chunkX149, chunkY149, 1224512503), (chunkX150, chunkY150, 303792127), (chunkX151, chunkY151, 12058531), (chunkX153, chunkY153, 8126431), (chunkX159, chunkY159, 4194271), (chunkX161, chunkY161, 524287), (chunkX163, chunkY163, 16249951), (chunkX164, chunkY164, 8126401), (chunkX167, chunkY167, 574801)] 192 chunkX168 chunkY168 253951 = true := by
  decide +kernel
private theorem chunkKill168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX168 chunkY168 253951 → False := by
  apply chunk_sound C [(chunkX149, chunkY149, 1224512503), (chunkX150, chunkY150, 303792127), (chunkX151, chunkY151, 12058531), (chunkX153, chunkY153, 8126431), (chunkX159, chunkY159, 4194271), (chunkX161, chunkY161, 524287), (chunkX163, chunkY163, 16249951), (chunkX164, chunkY164, 8126401), (chunkX167, chunkY167, 574801)] ?_ 192 chunkX168 chunkY168 253951 chunkChecked168
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill149 C
  · exact chunkKill150 C
  · exact chunkKill151 C
  · exact chunkKill153 C
  · exact chunkKill159 C
  · exact chunkKill161 C
  · exact chunkKill163 C
  · exact chunkKill164 C
  · exact chunkKill167 C

-- Chunk 169: 265 search states, depth 22.
private def chunkX169 : List ℕ := [149503, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY169 : List ℕ := [131071, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked169 : chunkSearch [] 192 chunkX169 chunkY169 253951 = true := by
  decide +kernel
private theorem chunkKill169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX169 chunkY169 253951 → False := by
  apply chunk_sound C [] ?_ 192 chunkX169 chunkY169 253951 chunkChecked169
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 170: 360 search states, depth 21.
private def chunkX170 : List ℕ := [16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY170 : List ℕ := [149503, 131071, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked170 : chunkSearch [] 192 chunkX170 chunkY170 253951 = true := by
  decide +kernel
private theorem chunkKill170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX170 chunkY170 253951 → False := by
  apply chunk_sound C [] ?_ 192 chunkX170 chunkY170 253951 chunkChecked170
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 171: 313 search states, depth 25.
private def chunkX171 : List ℕ := [524287, 63487, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY171 : List ℕ := [470947, 262111, 131071, 94207, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked171 : chunkSearch [] 192 chunkX171 chunkY171 1048447 = true := by
  decide +kernel
private theorem chunkKill171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX171 chunkY171 1048447 → False := by
  apply chunk_sound C [] ?_ 192 chunkX171 chunkY171 1048447 chunkChecked171
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 172: 293 search states, depth 19.
private def chunkX172 : List ℕ := [1048447, 524287, 253951, 94207, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY172 : List ℕ := [1048573, 507901, 262111, 131071, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked172 : chunkSearch [] 192 chunkX172 chunkY172 2096893 = true := by
  decide +kernel
private theorem chunkKill172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX172 chunkY172 2096893 → False := by
  apply chunk_sound C [] ?_ 192 chunkX172 chunkY172 2096893 chunkChecked172
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 173: 349 search states, depth 30.
private def chunkX173 : List ℕ := [524287, 253951, 94207, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY173 : List ℕ := [507901, 262111, 131071, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked173 : chunkSearch [(chunkX172, chunkY172, 2096893)] 192 chunkX173 chunkY173 1048447 = true := by
  decide +kernel
private theorem chunkKill173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX173 chunkY173 1048447 → False := by
  apply chunk_sound C [(chunkX172, chunkY172, 2096893)] ?_ 192 chunkX173 chunkY173 1048447 chunkChecked173
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill172 C

-- Chunk 174: 405 search states, depth 31.
private def chunkX174 : List ℕ := [253951, 94207, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY174 : List ℕ := [131071, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked174 : chunkSearch [(chunkX173, chunkY173, 1048447)] 192 chunkX174 chunkY174 262111 = true := by
  decide +kernel
private theorem chunkKill174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX174 chunkY174 262111 → False := by
  apply chunk_sound C [(chunkX173, chunkY173, 1048447)] ?_ 192 chunkX174 chunkY174 262111 chunkChecked174
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill173 C

-- Chunk 175: 311 search states, depth 23.
private def chunkX175 : List ℕ := [94207, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY175 : List ℕ := [253951, 131071, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked175 : chunkSearch [] 192 chunkX175 chunkY175 262111 = true := by
  decide +kernel
private theorem chunkKill175 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX175 chunkY175 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX175 chunkY175 262111 chunkChecked175
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 176: 251 search states, depth 34.
private def chunkX176 : List ℕ := [8126431, 2620927, 2373247, 1048573, 524287, 262111, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY176 : List ℕ := [16252861, 12058531, 4746493, 4194271, 524221, 507901, 470947, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked176 : chunkSearch [] 192 chunkX176 chunkY176 16252861 = true := by
  decide +kernel
private theorem chunkKill176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX176 chunkY176 16252861 → False := by
  apply chunk_sound C [] ?_ 192 chunkX176 chunkY176 16252861 chunkChecked176
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 177: 251 search states, depth 22.
private def chunkX177 : List ℕ := [2373247, 1048573, 524287, 262111, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY177 : List ℕ := [4194271, 2620927, 524221, 507901, 470947, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked177 : chunkSearch [] 192 chunkX177 chunkY177 4746493 = true := by
  decide +kernel
private theorem chunkKill177 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX177 chunkY177 4746493 → False := by
  apply chunk_sound C [] ?_ 192 chunkX177 chunkY177 4746493 chunkChecked177
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 178: 294 search states, depth 37.
private def chunkX178 : List ℕ := [2373247, 1048573, 524287, 262111, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY178 : List ℕ := [524221, 507901, 470947, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked178 : chunkSearch [(chunkX176, chunkY176, 16252861), (chunkX177, chunkY177, 4746493)] 192 chunkX178 chunkY178 2620927 = true := by
  decide +kernel
private theorem chunkKill178 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX178 chunkY178 2620927 → False := by
  apply chunk_sound C [(chunkX176, chunkY176, 16252861), (chunkX177, chunkY177, 4746493)] ?_ 192 chunkX178 chunkY178 2620927 chunkChecked178
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill176 C
  · exact chunkKill177 C

-- Chunk 179: 252 search states, depth 17.
private def chunkX179 : List ℕ := [1048573, 524287, 262111, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY179 : List ℕ := [2620927, 2373247, 524221, 507901, 470947, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked179 : chunkSearch [] 192 chunkX179 chunkY179 4194271 = true := by
  decide +kernel
private theorem chunkKill179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX179 chunkY179 4194271 → False := by
  apply chunk_sound C [] ?_ 192 chunkX179 chunkY179 4194271 chunkChecked179
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 180: 319 search states, depth 17.
private def chunkX180 : List ℕ := [2373247, 524287, 262111, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY180 : List ℕ := [1048573, 524221, 507901, 470947, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked180 : chunkSearch [] 192 chunkX180 chunkY180 2620927 = true := by
  decide +kernel
private theorem chunkKill180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX180 chunkY180 2620927 → False := by
  apply chunk_sound C [] ?_ 192 chunkX180 chunkY180 2620927 chunkChecked180
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 181: 345 search states, depth 33.
private def chunkX181 : List ℕ := [524287, 262111, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY181 : List ℕ := [524221, 507901, 470947, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked181 : chunkSearch [(chunkX178, chunkY178, 2620927), (chunkX179, chunkY179, 4194271), (chunkX180, chunkY180, 2620927)] 192 chunkX181 chunkY181 1048573 = true := by
  decide +kernel
private theorem chunkKill181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX181 chunkY181 1048573 → False := by
  apply chunk_sound C [(chunkX178, chunkY178, 2620927), (chunkX179, chunkY179, 4194271), (chunkX180, chunkY180, 2620927)] ?_ 192 chunkX181 chunkY181 1048573 chunkChecked181
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill178 C
  · exact chunkKill179 C
  · exact chunkKill180 C

-- Chunk 182: 293 search states, depth 23.
private def chunkX182 : List ℕ := [262111, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY182 : List ℕ := [507901, 470947, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked182 : chunkSearch [(chunkX181, chunkY181, 1048573)] 192 chunkX182 chunkY182 524221 = true := by
  decide +kernel
private theorem chunkKill182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX182 chunkY182 524221 → False := by
  apply chunk_sound C [(chunkX181, chunkY181, 1048573)] ?_ 192 chunkX182 chunkY182 524221 chunkChecked182
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill181 C

-- Chunk 183: 299 search states, depth 26.
private def chunkX183 : List ℕ := [524287, 507901, 470947, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY183 : List ℕ := [262111, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked183 : chunkSearch [] 192 chunkX183 chunkY183 1048447 = true := by
  decide +kernel
private theorem chunkKill183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX183 chunkY183 1048447 → False := by
  apply chunk_sound C [] ?_ 192 chunkX183 chunkY183 1048447 chunkChecked183
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 184: 287 search states, depth 20.
private def chunkX184 : List ℕ := [1048447, 524287, 470947, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY184 : List ℕ := [507901, 262111, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked184 : chunkSearch [] 192 chunkX184 chunkY184 1048573 = true := by
  decide +kernel
private theorem chunkKill184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX184 chunkY184 1048573 → False := by
  apply chunk_sound C [] ?_ 192 chunkX184 chunkY184 1048573 chunkChecked184
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 185: 329 search states, depth 18.
private def chunkX185 : List ℕ := [1048573, 1048447, 524287, 507901, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY185 : List ℕ := [470947, 262111, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked185 : chunkSearch [] 192 chunkX185 chunkY185 2096893 = true := by
  decide +kernel
private theorem chunkKill185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX185 chunkY185 2096893 → False := by
  apply chunk_sound C [] ?_ 192 chunkX185 chunkY185 2096893 chunkChecked185
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 186: 272 search states, depth 18.
private def chunkX186 : List ℕ := [524287, 507901, 253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY186 : List ℕ := [470947, 262111, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked186 : chunkSearch [(chunkX185, chunkY185, 2096893)] 192 chunkX186 chunkY186 1048447 = true := by
  decide +kernel
private theorem chunkKill186 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX186 chunkY186 1048447 → False := by
  apply chunk_sound C [(chunkX185, chunkY185, 2096893)] ?_ 192 chunkX186 chunkY186 1048447 chunkChecked186
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill185 C

-- Chunk 187: 297 search states, depth 21.
private def chunkX187 : List ℕ := [253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY187 : List ℕ := [470947, 262111, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked187 : chunkSearch [(chunkX186, chunkY186, 1048447)] 192 chunkX187 chunkY187 507901 = true := by
  decide +kernel
private theorem chunkKill187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX187 chunkY187 507901 → False := by
  apply chunk_sound C [(chunkX186, chunkY186, 1048447)] ?_ 192 chunkX187 chunkY187 507901 chunkChecked187
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill186 C

-- Chunk 188: 353 search states, depth 25.
private def chunkX188 : List ℕ := [253951, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY188 : List ℕ := [94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked188 : chunkSearch [(chunkX182, chunkY182, 524221), (chunkX183, chunkY183, 1048447), (chunkX184, chunkY184, 1048573), (chunkX187, chunkY187, 507901)] 192 chunkX188 chunkY188 262111 = true := by
  decide +kernel
private theorem chunkKill188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX188 chunkY188 262111 → False := by
  apply chunk_sound C [(chunkX182, chunkY182, 524221), (chunkX183, chunkY183, 1048447), (chunkX184, chunkY184, 1048573), (chunkX187, chunkY187, 507901)] ?_ 192 chunkX188 chunkY188 262111 chunkChecked188
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill182 C
  · exact chunkKill183 C
  · exact chunkKill184 C
  · exact chunkKill187 C

-- Chunk 189: 267 search states, depth 20.
private def chunkX189 : List ℕ := [524287, 524221, 262111, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY189 : List ℕ := [470947, 253951, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked189 : chunkSearch [] 192 chunkX189 chunkY189 730111 = true := by
  decide +kernel
private theorem chunkKill189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX189 chunkY189 730111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX189 chunkY189 730111 chunkChecked189
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 190: 394 search states, depth 24.
private def chunkX190 : List ℕ := [262111, 131071, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY190 : List ℕ := [253951, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked190 : chunkSearch [(chunkX189, chunkY189, 730111)] 192 chunkX190 chunkY190 470947 = true := by
  decide +kernel
private theorem chunkKill190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX190 chunkY190 470947 → False := by
  apply chunk_sound C [(chunkX189, chunkY189, 730111)] ?_ 192 chunkX190 chunkY190 470947 chunkChecked190
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill189 C

-- Chunk 191: 264 search states, depth 18.
private def chunkX191 : List ℕ := [253951, 18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY191 : List ℕ := [131071, 94207, 63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked191 : chunkSearch [] 192 chunkX191 chunkY191 262111 = true := by
  decide +kernel
private theorem chunkKill191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX191 chunkY191 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX191 chunkY191 262111 chunkChecked191
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 192: 479 search states, depth 33.
private def chunkX192 : List ℕ := [18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY192 : List ℕ := [63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked192 : chunkSearch [(chunkX174, chunkY174, 262111), (chunkX175, chunkY175, 262111), (chunkX188, chunkY188, 262111), (chunkX190, chunkY190, 470947), (chunkX191, chunkY191, 262111)] 192 chunkX192 chunkY192 94207 = true := by
  decide +kernel
private theorem chunkKill192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX192 chunkY192 94207 → False := by
  apply chunk_sound C [(chunkX174, chunkY174, 262111), (chunkX175, chunkY175, 262111), (chunkX188, chunkY188, 262111), (chunkX190, chunkY190, 470947), (chunkX191, chunkY191, 262111)] ?_ 192 chunkX192 chunkY192 94207 chunkChecked192
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill174 C
  · exact chunkKill175 C
  · exact chunkKill188 C
  · exact chunkKill190 C
  · exact chunkKill191 C

-- Chunk 193: 282 search states, depth 17.
private def chunkX193 : List ℕ := [8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY193 : List ℕ := [45631, 26863, 18541, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked193 : chunkSearch [] 192 chunkX193 chunkY193 63487 = true := by
  decide +kernel
private theorem chunkKill193 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX193 chunkY193 63487 → False := by
  apply chunk_sound C [] ?_ 192 chunkX193 chunkY193 63487 chunkChecked193
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 194: 278 search states, depth 22.
private def chunkX194 : List ℕ := [8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY194 : List ℕ := [18541, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked194 : chunkSearch [(chunkX193, chunkY193, 63487)] 192 chunkX194 chunkY194 26863 = true := by
  decide +kernel
private theorem chunkKill194 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX194 chunkY194 26863 → False := by
  apply chunk_sound C [(chunkX193, chunkY193, 63487)] ?_ 192 chunkX194 chunkY194 26863 chunkChecked194
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill193 C

-- Chunk 195: 299 search states, depth 37.
private def chunkX195 : List ℕ := [5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY195 : List ℕ := [7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked195 : chunkSearch [(chunkX168, chunkY168, 253951), (chunkX169, chunkY169, 253951), (chunkX170, chunkY170, 253951), (chunkX171, chunkY171, 1048447), (chunkX192, chunkY192, 94207), (chunkX194, chunkY194, 26863)] 192 chunkX195 chunkY195 8191 = true := by
  decide +kernel
private theorem chunkKill195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX195 chunkY195 8191 → False := by
  apply chunk_sound C [(chunkX168, chunkY168, 253951), (chunkX169, chunkY169, 253951), (chunkX170, chunkY170, 253951), (chunkX171, chunkY171, 1048447), (chunkX192, chunkY192, 94207), (chunkX194, chunkY194, 26863)] ?_ 192 chunkX195 chunkY195 8191 chunkChecked195
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill168 C
  · exact chunkKill169 C
  · exact chunkKill170 C
  · exact chunkKill171 C
  · exact chunkKill192 C
  · exact chunkKill194 C

-- Chunk 196: 261 search states, depth 26.
private def chunkX196 : List ℕ := [1048573, 1048447, 524287, 131071, 11677, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY196 : List ℕ := [5795263, 4194271, 2991103, 2096893, 730111, 723973, 362203, 262111, 253951, 94207, 63487, 45631, 16381, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked196 : chunkSearch [] 192 chunkX196 chunkY196 8126401 = true := by
  decide +kernel
private theorem chunkKill196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX196 chunkY196 8126401 → False := by
  apply chunk_sound C [] ?_ 192 chunkX196 chunkY196 8126401 chunkChecked196
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 197: 292 search states, depth 28.
private def chunkX197 : List ℕ := [4194271, 2991103, 2096893, 1048447, 524287, 131071, 11677, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY197 : List ℕ := [23928823, 16777183, 1048573, 730111, 723973, 362203, 262111, 253951, 94207, 63487, 45631, 16381, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked197 : chunkSearch [] 192 chunkX197 chunkY197 32505793 = true := by
  decide +kernel
private theorem chunkKill197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX197 chunkY197 32505793 → False := by
  apply chunk_sound C [] ?_ 192 chunkX197 chunkY197 32505793 chunkChecked197
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 198: 269 search states, depth 19.
private def chunkX198 : List ℕ := [2096893, 1048447, 524287, 131071, 11677, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY198 : List ℕ := [1048573, 730111, 723973, 362203, 262111, 253951, 94207, 63487, 45631, 16381, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked198 : chunkSearch [(chunkX197, chunkY197, 32505793)] 192 chunkX198 chunkY198 2991103 = true := by
  decide +kernel
private theorem chunkKill198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX198 chunkY198 2991103 → False := by
  apply chunk_sound C [(chunkX197, chunkY197, 32505793)] ?_ 192 chunkX198 chunkY198 2991103 chunkChecked198
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill197 C

-- Chunk 199: 286 search states, depth 23.
private def chunkX199 : List ℕ := [524287, 131071, 11677, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY199 : List ℕ := [723973, 362203, 262111, 253951, 94207, 63487, 45631, 16381, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked199 : chunkSearch [(chunkX196, chunkY196, 8126401), (chunkX198, chunkY198, 2991103)] 192 chunkX199 chunkY199 730111 = true := by
  decide +kernel
private theorem chunkKill199 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX199 chunkY199 730111 → False := by
  apply chunk_sound C [(chunkX196, chunkY196, 8126401), (chunkX198, chunkY198, 2991103)] ?_ 192 chunkX199 chunkY199 730111 chunkChecked199
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill196 C
  · exact chunkKill198 C

-- Chunk 200: 255 search states, depth 29.
private def chunkX200 : List ℕ := [131071, 11677, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY200 : List ℕ := [362203, 262111, 253951, 94207, 63487, 45631, 16381, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked200 : chunkSearch [(chunkX199, chunkY199, 730111)] 192 chunkX200 chunkY200 524287 = true := by
  decide +kernel
private theorem chunkKill200 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX200 chunkY200 524287 → False := by
  apply chunk_sound C [(chunkX199, chunkY199, 730111)] ?_ 192 chunkX200 chunkY200 524287 chunkChecked200
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill199 C

-- Chunk 201: 392 search states, depth 49.
private def chunkX201 : List ℕ := [131071, 11677, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY201 : List ℕ := [94207, 63487, 45631, 16381, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked201 : chunkSearch [(chunkX200, chunkY200, 524287)] 192 chunkX201 chunkY201 253951 = true := by
  decide +kernel
private theorem chunkKill201 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX201 chunkY201 253951 → False := by
  apply chunk_sound C [(chunkX200, chunkY200, 524287)] ?_ 192 chunkX201 chunkY201 253951 chunkChecked201
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill200 C

-- Chunk 202: 354 search states, depth 43.
private def chunkX202 : List ℕ := [253951, 11677, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY202 : List ℕ := [131071, 94207, 63487, 45631, 16381, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked202 : chunkSearch [] 192 chunkX202 chunkY202 262111 = true := by
  decide +kernel
private theorem chunkKill202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX202 chunkY202 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX202 chunkY202 262111 chunkChecked202
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 203: 265 search states, depth 18.
private def chunkX203 : List ℕ := [11677, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY203 : List ℕ := [253951, 131071, 94207, 63487, 45631, 16381, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked203 : chunkSearch [] 192 chunkX203 chunkY203 262111 = true := by
  decide +kernel
private theorem chunkKill203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX203 chunkY203 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX203 chunkY203 262111 chunkChecked203
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 204: 251 search states, depth 32.
private def chunkX204 : List ℕ := [524287, 131071, 94207, 63487, 16381, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY204 : List ℕ := [45631, 11677, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked204 : chunkSearch [] 192 chunkX204 chunkY204 524287 = true := by
  decide +kernel
private theorem chunkKill204 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX204 chunkY204 524287 → False := by
  apply chunk_sound C [] ?_ 192 chunkX204 chunkY204 524287 chunkChecked204
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 205: 270 search states, depth 30.
private def chunkX205 : List ℕ := [94207, 63487, 16381, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY205 : List ℕ := [45631, 11677, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked205 : chunkSearch [(chunkX204, chunkY204, 524287)] 192 chunkX205 chunkY205 131071 = true := by
  decide +kernel
private theorem chunkKill205 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX205 chunkY205 131071 → False := by
  apply chunk_sound C [(chunkX204, chunkY204, 524287)] ?_ 192 chunkX205 chunkY205 131071 chunkChecked205
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill204 C

-- Chunk 206: 340 search states, depth 22.
private def chunkX206 : List ℕ := [16381, 8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY206 : List ℕ := [11677, 7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked206 : chunkSearch [(chunkX205, chunkY205, 131071)] 192 chunkX206 chunkY206 45631 = true := by
  decide +kernel
private theorem chunkKill206 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX206 chunkY206 45631 → False := by
  apply chunk_sound C [(chunkX205, chunkY205, 131071)] ?_ 192 chunkX206 chunkY206 45631 chunkChecked206
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill205 C

-- Chunk 207: 277 search states, depth 61.
private def chunkX207 : List ℕ := [8191, 5839, 127, 73, 37, 31, 23, 19, 3]
private def chunkY207 : List ℕ := [7873, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked207 : chunkSearch [(chunkX201, chunkY201, 253951), (chunkX202, chunkY202, 262111), (chunkX203, chunkY203, 262111), (chunkX206, chunkY206, 45631)] 192 chunkX207 chunkY207 11677 = true := by
  decide +kernel
private theorem chunkKill207 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX207 chunkY207 11677 → False := by
  apply chunk_sound C [(chunkX201, chunkY201, 253951), (chunkX202, chunkY202, 262111), (chunkX203, chunkY203, 262111), (chunkX206, chunkY206, 45631)] ?_ 192 chunkX207 chunkY207 11677 chunkChecked207
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill201 C
  · exact chunkKill202 C
  · exact chunkKill203 C
  · exact chunkKill206 C

-- Chunk 208: 259 search states, depth 21.
private def chunkX208 : List ℕ := [9343, 8191, 7129, 127, 73, 37, 31, 23, 19, 3]
private def chunkY208 : List ℕ := [16381, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked208 : chunkSearch [] 192 chunkX208 chunkY208 131071 = true := by
  decide +kernel
private theorem chunkKill208 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX208 chunkY208 131071 → False := by
  apply chunk_sound C [] ?_ 192 chunkX208 chunkY208 131071 chunkChecked208
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 209: 264 search states, depth 28.
private def chunkX209 : List ℕ := [8191, 7129, 127, 73, 37, 31, 23, 19, 3]
private def chunkY209 : List ℕ := [9343, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked209 : chunkSearch [] 192 chunkX209 chunkY209 16381 = true := by
  decide +kernel
private theorem chunkKill209 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX209 chunkY209 16381 → False := by
  apply chunk_sound C [] ?_ 192 chunkX209 chunkY209 16381 chunkChecked209
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 210: 314 search states, depth 25.
private def chunkX210 : List ℕ := [81919, 62983, 9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY210 : List ℕ := [131071, 94207, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked210 : chunkSearch [] 192 chunkX210 chunkY210 262111 = true := by
  decide +kernel
private theorem chunkKill210 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX210 chunkY210 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX210 chunkY210 262111 chunkChecked210
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 211: 277 search states, depth 24.
private def chunkX211 : List ℕ := [94207, 62983, 9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY211 : List ℕ := [186859, 163819, 131071, 81919, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked211 : chunkSearch [] 192 chunkX211 chunkY211 262111 = true := by
  decide +kernel
private theorem chunkKill211 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX211 chunkY211 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX211 chunkY211 262111 chunkChecked211
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 212: 302 search states, depth 23.
private def chunkX212 : List ℕ := [262111, 131071, 62983, 9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY212 : List ℕ := [235519, 186859, 163819, 94207, 81919, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked212 : chunkSearch [] 192 chunkX212 chunkY212 524221 = true := by
  decide +kernel
private theorem chunkKill212 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX212 chunkY212 524221 → False := by
  apply chunk_sound C [] ?_ 192 chunkX212 chunkY212 524221 chunkChecked212
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 213: 486 search states, depth 34.
private def chunkX213 : List ℕ := [131071, 62983, 9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY213 : List ℕ := [163819, 94207, 81919, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked213 : chunkSearch [(chunkX212, chunkY212, 524221)] 192 chunkX213 chunkY213 186859 = true := by
  decide +kernel
private theorem chunkKill213 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX213 chunkY213 186859 → False := by
  apply chunk_sound C [(chunkX212, chunkY212, 524221)] ?_ 192 chunkX213 chunkY213 186859 chunkChecked213
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill212 C

-- Chunk 214: 296 search states, depth 23.
private def chunkX214 : List ℕ := [62983, 9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY214 : List ℕ := [94207, 81919, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked214 : chunkSearch [(chunkX213, chunkY213, 186859)] 192 chunkX214 chunkY214 131071 = true := by
  decide +kernel
private theorem chunkKill214 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX214 chunkY214 131071 → False := by
  apply chunk_sound C [(chunkX213, chunkY213, 186859)] ?_ 192 chunkX214 chunkY214 131071 chunkChecked214
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill213 C

-- Chunk 215: 396 search states, depth 29.
private def chunkX215 : List ℕ := [524287, 131071, 94207, 81919, 9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY215 : List ℕ := [262111, 62983, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked215 : chunkSearch [] 192 chunkX215 chunkY215 655351 = true := by
  decide +kernel
private theorem chunkKill215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX215 chunkY215 655351 → False := by
  apply chunk_sound C [] ?_ 192 chunkX215 chunkY215 655351 chunkChecked215
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 216: 308 search states, depth 26.
private def chunkX216 : List ℕ := [94207, 81919, 9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY216 : List ℕ := [62983, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked216 : chunkSearch [(chunkX215, chunkY215, 655351)] 192 chunkX216 chunkY216 131071 = true := by
  decide +kernel
private theorem chunkKill216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX216 chunkY216 131071 → False := by
  apply chunk_sound C [(chunkX215, chunkY215, 655351)] ?_ 192 chunkX216 chunkY216 131071 chunkChecked216
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill215 C

-- Chunk 217: 266 search states, depth 26.
private def chunkX217 : List ℕ := [186859, 131071, 94207, 9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY217 : List ℕ := [163819, 81919, 62983, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked217 : chunkSearch [] 192 chunkX217 chunkY217 262111 = true := by
  decide +kernel
private theorem chunkKill217 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX217 chunkY217 262111 → False := by
  apply chunk_sound C [] ?_ 192 chunkX217 chunkY217 262111 chunkChecked217
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 218: 368 search states, depth 20.
private def chunkX218 : List ℕ := [9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY218 : List ℕ := [81919, 62983, 20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked218 : chunkSearch [(chunkX217, chunkY217, 262111)] 192 chunkX218 chunkY218 94207 = true := by
  decide +kernel
private theorem chunkKill218 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX218 chunkY218 94207 → False := by
  apply chunk_sound C [(chunkX217, chunkY217, 262111)] ?_ 192 chunkX218 chunkY218 94207 chunkChecked218
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill217 C

-- Chunk 219: 396 search states, depth 49.
private def chunkX219 : List ℕ := [9343, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY219 : List ℕ := [20479, 16381, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked219 : chunkSearch [(chunkX210, chunkY210, 262111), (chunkX211, chunkY211, 262111), (chunkX214, chunkY214, 131071), (chunkX216, chunkY216, 131071), (chunkX218, chunkY218, 94207)] 192 chunkX219 chunkY219 62983 = true := by
  decide +kernel
private theorem chunkKill219 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX219 chunkY219 62983 → False := by
  apply chunk_sound C [(chunkX210, chunkY210, 262111), (chunkX211, chunkY211, 262111), (chunkX214, chunkY214, 131071), (chunkX216, chunkY216, 131071), (chunkX218, chunkY218, 94207)] ?_ 192 chunkX219 chunkY219 62983 chunkChecked219
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill210 C
  · exact chunkKill211 C
  · exact chunkKill214 C
  · exact chunkKill216 C
  · exact chunkKill218 C

-- Chunk 220: 251 search states, depth 25.
private def chunkX220 : List ℕ := [20479, 16381, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY220 : List ℕ := [9343, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked220 : chunkSearch [] 192 chunkX220 chunkY220 20479 = true := by
  decide +kernel
private theorem chunkKill220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX220 chunkY220 20479 → False := by
  apply chunk_sound C [] ?_ 192 chunkX220 chunkY220 20479 chunkChecked220
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 221: 292 search states, depth 23.
private def chunkX221 : List ℕ := [16381, 8191, 7873, 127, 73, 37, 31, 23, 19, 3]
private def chunkY221 : List ℕ := [20479, 9343, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked221 : chunkSearch [] 192 chunkX221 chunkY221 26863 = true := by
  decide +kernel
private theorem chunkKill221 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX221 chunkY221 26863 → False := by
  apply chunk_sound C [] ?_ 192 chunkX221 chunkY221 26863 chunkChecked221
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 222: 350 search states, depth 54.
private def chunkX222 : List ℕ := [10159, 9343, 8191, 127, 73, 37, 31, 23, 19, 3]
private def chunkY222 : List ℕ := [7873, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked222 : chunkSearch [] 192 chunkX222 chunkY222 16381 = true := by
  decide +kernel
private theorem chunkKill222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX222 chunkY222 16381 → False := by
  apply chunk_sound C [] ?_ 192 chunkX222 chunkY222 16381 chunkChecked222
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 223: 276 search states, depth 19.
private def chunkX223 : List ℕ := [16381, 9343, 8191, 127, 73, 37, 31, 23, 19, 3]
private def chunkY223 : List ℕ := [20479, 10159, 7873, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked223 : chunkSearch [] 192 chunkX223 chunkY223 29209 = true := by
  decide +kernel
private theorem chunkKill223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX223 chunkY223 29209 → False := by
  apply chunk_sound C [] ?_ 192 chunkX223 chunkY223 29209 chunkChecked223
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 224: 252 search states, depth 20.
private def chunkX224 : List ℕ := [9343, 8191, 127, 73, 37, 31, 23, 19, 3]
private def chunkY224 : List ℕ := [10159, 7873, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked224 : chunkSearch [(chunkX223, chunkY223, 29209)] 192 chunkX224 chunkY224 16381 = true := by
  decide +kernel
private theorem chunkKill224 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX224 chunkY224 16381 → False := by
  apply chunk_sound C [(chunkX223, chunkY223, 29209)] ?_ 192 chunkX224 chunkY224 16381 chunkChecked224
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill223 C

-- Chunk 225: 331 search states, depth 25.
private def chunkX225 : List ℕ := [8191, 127, 73, 37, 31, 23, 19, 3]
private def chunkY225 : List ℕ := [10159, 9343, 7873, 7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked225 : chunkSearch [] 192 chunkX225 chunkY225 16381 = true := by
  decide +kernel
private theorem chunkKill225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX225 chunkY225 16381 → False := by
  apply chunk_sound C [] ?_ 192 chunkX225 chunkY225 16381 chunkChecked225
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 226: 440 search states, depth 24.
private def chunkX226 : List ℕ := [127, 73, 37, 31, 23, 19, 3]
private def chunkY226 : List ℕ := [7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked226 : chunkSearch [(chunkX219, chunkY219, 62983), (chunkX220, chunkY220, 20479), (chunkX221, chunkY221, 26863), (chunkX222, chunkY222, 16381), (chunkX224, chunkY224, 16381), (chunkX225, chunkY225, 16381)] 192 chunkX226 chunkY226 7873 = true := by
  decide +kernel
private theorem chunkKill226 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX226 chunkY226 7873 → False := by
  apply chunk_sound C [(chunkX219, chunkY219, 62983), (chunkX220, chunkY220, 20479), (chunkX221, chunkY221, 26863), (chunkX222, chunkY222, 16381), (chunkX224, chunkY224, 16381), (chunkX225, chunkY225, 16381)] ?_ 192 chunkX226 chunkY226 7873 chunkChecked226
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill219 C
  · exact chunkKill220 C
  · exact chunkKill221 C
  · exact chunkKill222 C
  · exact chunkKill224 C
  · exact chunkKill225 C

-- Chunk 227: 405 search states, depth 67.
private def chunkX227 : List ℕ := [127, 73, 37, 31, 23, 19, 3]
private def chunkY227 : List ℕ := [2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked227 : chunkSearch [(chunkX59, chunkY59, 94207), (chunkX140, chunkY140, 74167), (chunkX148, chunkY148, 9343), (chunkX195, chunkY195, 8191), (chunkX207, chunkY207, 11677), (chunkX208, chunkY208, 131071), (chunkX209, chunkY209, 16381), (chunkX226, chunkY226, 7873)] 192 chunkX227 chunkY227 3967 = true := by
  decide +kernel
private theorem chunkKill227 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX227 chunkY227 3967 → False := by
  apply chunk_sound C [(chunkX59, chunkY59, 94207), (chunkX140, chunkY140, 74167), (chunkX148, chunkY148, 9343), (chunkX195, chunkY195, 8191), (chunkX207, chunkY207, 11677), (chunkX208, chunkY208, 131071), (chunkX209, chunkY209, 16381), (chunkX226, chunkY226, 7873)] ?_ 192 chunkX227 chunkY227 3967 chunkChecked227
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill59 C
  · exact chunkKill140 C
  · exact chunkKill148 C
  · exact chunkKill195 C
  · exact chunkKill207 C
  · exact chunkKill208 C
  · exact chunkKill209 C
  · exact chunkKill226 C

-- Chunk 228: 303 search states, depth 41.
private def chunkX228 : List ℕ := [73, 37, 31, 23, 19, 3]
private def chunkY228 : List ℕ := [61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked228 : chunkSearch [(chunkX49, chunkY49, 40639), (chunkX227, chunkY227, 3967)] 192 chunkX228 chunkY228 127 = true := by
  decide +kernel
private theorem chunkKill228 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX228 chunkY228 127 → False := by
  apply chunk_sound C [(chunkX49, chunkY49, 40639), (chunkX227, chunkY227, 3967)] ?_ 192 chunkX228 chunkY228 127 chunkChecked228
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill49 C
  · exact chunkKill227 C

-- Chunk 229: 323 search states, depth 23.
private def chunkX229 : List ℕ := [31, 23, 19, 3]
private def chunkY229 : List ℕ := [11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked229 : chunkSearch [(chunkX48, chunkY48, 229), (chunkX228, chunkY228, 127)] 192 chunkX229 chunkY229 37 = true := by
  decide +kernel
private theorem chunkKill229 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX229 chunkY229 37 → False := by
  apply chunk_sound C [(chunkX48, chunkY48, 229), (chunkX228, chunkY228, 127)] ?_ 192 chunkX229 chunkY229 37 chunkChecked229
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill48 C
  · exact chunkKill228 C

-- Chunk 230: 410 search states, depth 30.
private def chunkX230 : List ℕ := [1951, 73, 61, 37, 31, 29, 19, 3]
private def chunkY230 : List ℕ := [8467, 8191, 487, 463, 127, 23, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked230 : chunkSearch [] 192 chunkX230 chunkY230 9343 = true := by
  decide +kernel
private theorem chunkKill230 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX230 chunkY230 9343 → False := by
  apply chunk_sound C [] ?_ 192 chunkX230 chunkY230 9343 chunkChecked230
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 231: 275 search states, depth 18.
private def chunkX231 : List ℕ := [1279, 751, 487, 127, 73, 61, 47, 37, 31, 19, 3]
private def chunkY231 : List ℕ := [29, 23, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked231 : chunkSearch [] 192 chunkX231 chunkY231 2557 = true := by
  decide +kernel
private theorem chunkKill231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX231 chunkY231 2557 → False := by
  apply chunk_sound C [] ?_ 192 chunkX231 chunkY231 2557 chunkChecked231
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 232: 263 search states, depth 25.
private def chunkX232 : List ℕ := [47, 37, 31, 19, 3]
private def chunkY232 : List ℕ := [29, 23, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked232 : chunkSearch [(chunkX231, chunkY231, 2557)] 192 chunkX232 chunkY232 61 = true := by
  decide +kernel
private theorem chunkKill232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX232 chunkY232 61 → False := by
  apply chunk_sound C [(chunkX231, chunkY231, 2557)] ?_ 192 chunkX232 chunkY232 61 chunkChecked232
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill231 C

-- Chunk 233: 282 search states, depth 23.
private def chunkX233 : List ℕ := [31, 19, 3]
private def chunkY233 : List ℕ := [29, 23, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked233 : chunkSearch [(chunkX232, chunkY232, 61)] 192 chunkX233 chunkY233 37 = true := by
  decide +kernel
private theorem chunkKill233 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX233 chunkY233 37 → False := by
  apply chunk_sound C [(chunkX232, chunkY232, 61)] ?_ 192 chunkX233 chunkY233 37 chunkChecked233
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill232 C

-- Chunk 234: 296 search states, depth 48.
private def chunkX234 : List ℕ := [19, 3]
private def chunkY234 : List ℕ := [23, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked234 : chunkSearch [(chunkX230, chunkY230, 9343), (chunkX233, chunkY233, 37)] 192 chunkX234 chunkY234 29 = true := by
  decide +kernel
private theorem chunkKill234 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX234 chunkY234 29 → False := by
  apply chunk_sound C [(chunkX230, chunkY230, 9343), (chunkX233, chunkY233, 37)] ?_ 192 chunkX234 chunkY234 29 chunkChecked234
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill230 C
  · exact chunkKill233 C

-- Chunk 235: 116 search states, depth 23.
private def chunkX235 : List ℕ := []
private def chunkY235 : List ℕ := [5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked235 : chunkSearch [(chunkX22, chunkY22, 19), (chunkX229, chunkY229, 37), (chunkX234, chunkY234, 29)] 192 chunkX235 chunkY235 3 = true := by
  decide +kernel
private theorem chunkKill235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX235 chunkY235 3 → False := by
  apply chunk_sound C [(chunkX22, chunkY22, 19), (chunkX229, chunkY229, 37), (chunkX234, chunkY234, 29)] ?_ 192 chunkX235 chunkY235 3 chunkChecked235
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill22 C
  · exact chunkKill229 C
  · exact chunkKill234 C
/-- Complete finite search with no remaining arithmetic branch. -/
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([5, 7, 13, 79, 157, 313] : List ℕ), y ∉ P) : False := by
  apply chunkKill235 C
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Wall6Certificate

/-!
Unchecked cancellation/context wrapper for sole repeated odd prime 5^4 and
a = 6 modulo 12. Separate from the submitted Wall18 proof.
The five forced primes consume two factors of 5, leaving successor budget two.
-/

namespace Erdos1052W6Cancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

def fixedPrimes : Finset ℕ := {7, 13, 79, 157, 313}

theorem fixed_forced {a : ℕ} {P : Finset ℕ}
    (ha : a % 12 = 6)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    fixedPrimes ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 625 → c ∈ ({5} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 4) (by norm_num : Nat.Prime 5))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 65 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (by simp) 313 h313 (by norm_num)
  have h79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (by simp) 157 h157 (by norm_num)
  have h13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (by simp)
    ((by norm_num : 13 ∣ 65).trans hseed)
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by simp) 13 h13 (by norm_num)
  simp [fixedPrimes, Finset.insert_subset_iff, h7, h13, h79, h157, h313]

theorem fixed_cancel {a : ℕ} {P : Finset ℕ}
    (hW : fixedPrimes ⊆ P)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 1024 * ∏ p ∈ P \ fixedPrimes, (p + 1) =
      2 ^ a * 1625 * ∏ p ∈ P \ fixedPrimes, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  have hnum : (∏ p ∈ fixedPrimes, (p + 1)) = 444523520 := by decide
  have hden : (∏ p ∈ fixedPrimes, p) = 353274649 := by decide
  rw [hnum, hden, pow_succ] at E
  nlinarith only [E]

theorem residual_normalize {a : ℕ} {Q : Finset ℕ}
    (ha : a % 12 = 6) (ha10 : 10 ≤ a)
    (E : (2 ^ a + 1) * 1024 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 1625 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 10 + d ∧ 2 ^ a + 1 = 65 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 25) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha10
  have hseed : 65 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 10 = 1024 by norm_num] at E
  nlinarith only [E]

theorem residual_facts {a : ℕ} {Q : Finset ℕ}
    (ha : a % 12 = 6) (ha10 : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h5 : 5 ∉ Q)
    (E : (2 ^ a + 1) * 1024 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 1625 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 5 ^ 3 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize ha ha10 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 25 → c ∈ ({2, 5} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h5
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc5 : c = 5 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 5 ^ 2 by simpa using h5))
      simp [hc5]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 25) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc5 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc5]) p hp hd
  · intro c hc hc2 hc5 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc5]) p hp p' hp' hd hd'
  · intro c hc hc2 hc5 p hp
    exact S6 c hc hc2 (by simp [hc2, hc5]) p hp
  · intro hd
    have hh : 5 ^ 3 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h5rhs : 5 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5 ^ 2)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h5rhs with h52 | h5prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h52)
      omega
    · obtain ⟨q, hqQ, h5q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 5).prime _).mp h5prod
      have hqeq : 5 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h5q
      subst q
      exact h5 hqQ

theorem residual_excluded {P : Finset ℕ} (h5 : 5 ∉ P) :
    ∀ y ∈ ([5, 7, 13, 79, 157, 313] : List ℕ), y ∉ P \ fixedPrimes := by
  intro y hy hmem
  obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5 hyP
  all_goals exact hyW (by simp [fixedPrimes])

/-- Context wrapper for the complete finite certificate. Concatenate this file
after Wall6CertificateUnchecked.lean for checking. -/
theorem excluded_branch {a : ℕ} {P : Finset ℕ}
    (ha : a % 12 = 6) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) : False := by
  have hW := fixed_forced ha hP E
  let Q := P \ fixedPrimes
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h5Q : 5 ∉ Q := fun hq => h5 (Finset.mem_sdiff.mp hq).1
  have EQ : (2 ^ a + 1) * 1024 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 1625 * ∏ q ∈ Q, q := fixed_cancel hW E
  obtain ⟨s1, s3, s6, led⟩ := residual_facts ha (by omega : 10 ≤ a) hQ h5Q EQ
  have E2048 : (2 ^ a + 1) * 2048 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 1625 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Wall6Certificate.Ctx Q a :=
    { hP := hQ, E := E2048, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  exact Erdos1052Wall6Certificate.forest_contradiction C (residual_excluded h5)

end Erdos1052W6Cancellation

/-!
The following five-divisibility exclusion is copied, with only a namespace rename,
from @AlfredMelson, PR #39927, head 486991d44d0aa2a447eafa369b5b768c0442a483.
https://github.com/lefttosolve2/open-math-agents/pull/39927
It uses @adammcarter's merged source/forest lemmas and the path argument credited
in that PR to @aroth01's PR #35099. The pending reduction's unresolved H1/H2 and
its main theorem are omitted; only its unconditional exclusion is reused.
-/

namespace Erdos1052FiveDividesExclusion

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem source_rules {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+5^4)*∏ p ∈ P,(p+1) = 2^(m+1)*5^4*∏ p ∈ P,p)
    (h4 : m%4=2) (h5 : 5 ∣ m) :
    ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1 := by
  have hns : ∀ {q : ℕ}, q ≠ 5 → q ∉ ({5} : Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  obtain ⟨s1,s2,s3,s4,_,s6,s7,s8⟩ := facts hP (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num)) E
  have h20 : m % (2*10) = 10 := by omega
  have hpow := one_add_pow_dvd_of_odd_mul (z:=2) h20
  have h41 : 41 ∣ 2^m+1 :=
    (show 41 ∣ 1+2^10 by decide).trans (by simpa only [add_comm 1] using hpow)
  have a41 := s2 41 (by norm_num) (by decide) (by decide) h41
  have a313 := s7 313 (by norm_num) (by decide) (by decide) (by decide)
  have a157 := s1 157 (by norm_num) (by decide) (by decide) 313 a313 (by decide)
  intro p hp q hq hq2 hq5 hd
  refine ⟨s1 q hq hq2 (hns hq5) p hp hd, ?_, s6 q hq hq2 (hns hq5) p hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 41 a41 hd (by decide)
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 41 a41 hd (by decide)
  · rintro rfl; exact s4 41 hq hq2 (hns hq5) h41 p hp hd
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 157 a157 hd (by decide)
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 313 a313 hd (by decide)
  · rintro rfl; exact s8 313 hq hq2 (hns hq5) (by decide) p hp hd

theorem witnessed_prefix {P : Finset ℕ} (U W : List ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (rules : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1)
    (cert : W.zipIdx.all (fun t : ℕ × ℕ => let q := t.1; let p := t.2; decide ((1 < q ∧ q < p ∧ q ∣ p) ∨ (p ≤ 2 ∨ p = 5 ∨ p ∈ U) ∨
        (q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q < p ∧ q ∣ p+1 ∧ (q ∉ U ∨ ¬ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∨ q*q ∣ p+1)))) = true) :
    ∀ p : ℕ, p ∈ P → p < W.length → p ∈ U := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hlt
    have hlen : p < (W.zipIdx).length := by simpa using hlt
    have row := List.all_eq_true.mp cert _ (List.getElem_mem (l:=W.zipIdx) (n:=p) hlen)
    rw [List.getElem_zipIdx] at row
    simp only [Nat.zero_add, decide_eq_true_eq] at row
    obtain ⟨hpp,hp2⟩ := hP p hp
    rcases row with ⟨hlo,hhi,hd⟩ | (hlow | h5 | hr) | ⟨hq,h2,h5,hltq,hd,fail⟩
    · rcases (Nat.dvd_prime hpp).mp hd with he | he <;> omega
    · have := hpp.two_le; omega
    · exact (no5 (h5 ▸ hp)).elim
    · exact hr
    · obtain ⟨hqP,ho,hsq⟩ := rules p hp _ hq h2 h5 hd
      rcases fail with hu | bad | sq
      · exact (hu (ih _ hltq hqP (by omega))).elim
      · exact (bad ho).elim
      · exact (hsq sq).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem small_candidates {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (rules : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1) :
    ∀ p : ℕ, p ∈ P → p < 1999 → p ∈ ([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ) := by
  let U : List ℕ := [3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993]
  let W : List ℕ := [
  [0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 3, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3],
  [2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 41, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 97, 2, 3, 2, 3, 2, 0],
  [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3],
  [2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 139, 2, 3, 2, 3, 2, 71, 2, 3, 2, 7, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13],
  [2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 83, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 11, 2, 3, 2, 13, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3],
  [2, 3, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 211, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 11, 2, 3, 2, 5, 2, 229, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 17, 2, 3, 2, 7, 2, 0],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 131, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 271, 2, 3, 2, 5, 2, 137, 2, 3],
  [2, 19, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 307, 2, 3, 2, 3, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 79, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 331, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 337, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 173, 2, 3, 2, 5, 2, 17, 2, 3],
  [2, 3, 2, 19, 2, 3, 2, 7, 2, 71, 2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 367, 2, 3, 2, 11, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7],
  [2, 47, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 197, 2, 3, 2, 7, 2, 13, 2, 3, 2, 3, 2, 17],
  [2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 3, 2, 103, 2, 3, 2, 3, 2, 83, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 23, 2, 7, 2, 3, 2, 3, 2, 43, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 439, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29],
  [2, 17, 2, 3, 2, 5, 2, 227, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 13],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3],
  [2, 7, 2, 17, 2, 3, 2, 19, 2, 101, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3],
  [2, 263, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 107, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 547, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 281, 2, 3, 2, 7, 2, 113, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3],
  [2, 3, 2, 577, 2, 3, 2, 13, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 293, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11],
  [2, 601, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 0],
  [2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3],
  [2, 3, 2, 163, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 661, 2, 3, 2, 5, 2, 83, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19],
  [2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 691, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 7],
  [2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 89, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 181, 2, 3],
  [2, 3, 2, 727, 2, 3, 2, 31, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 149, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 383, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 193, 2, 3, 2, 7, 2, 0],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 19, 2, 79, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 17, 2, 3],
  [2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 811, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 23, 2, 3, 2, 3, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17],
  [2, 13, 2, 3, 2, 5, 2, 829, 2, 3, 2, 11, 2, 13, 2, 3, 2, 3, 2, 167, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 7, 2, 3, 2, 3, 2, 17],
  [2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 431, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 37, 2, 13, 2, 3, 2, 5, 2, 23, 2, 3],
  [2, 17, 2, 877, 2, 3, 2, 7, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 223, 2, 3, 2, 3, 2, 179, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7],
  [2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 23, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 31, 2, 229, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 3, 2, 43],
  [2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 467, 2, 3, 2, 3, 2, 937, 2, 3, 2, 3, 2, 47, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 3, 2, 11, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2, 3, 2, 967, 2, 3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 3],
  [2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 0, 2, 3, 2, 3, 2]
].flatten
  have hn : W.length = 1999 := by decide +kernel
  have cert : W.zipIdx.all (fun t : ℕ × ℕ => let q := t.1; let p := t.2; decide ((1 < q ∧ q < p ∧ q ∣ p) ∨ (p ≤ 2 ∨ p = 5 ∨ p ∈ U) ∨
        (q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q < p ∧ q ∣ p+1 ∧ (q ∉ U ∨ ¬ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∨ q*q ∣ p+1)))) = true := by decide +kernel
  simpa only [hn] using witnessed_prefix U W hP no5 rules cert
-- Disjoint-path estimates adapted from aroth01's proof in PR #35099.
theorem balance_q {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*626*∏ p ∈ P,(p+1) = 2^(m+1)*625*∏ p ∈ P,p) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith


theorem upper_tail {P : Finset ℕ} {X : List ℕ} {N : ℕ} (hN5 : 5 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (led : ¬ 5^5 ∣ ∏ p ∈ P, (p+1))
    (hcl : ∀ p ∈ P, p < N → p ∈ X) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p:ℚ)) ≤
    (((N : ℚ)+1) / ((N:ℚ)-1)) ^ (X.length+4) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    exact hcX
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ X.length := by
    refine (Finset.card_le_card_of_injOn g (t := X.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)

  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ 4 := by
    by_contra h
    apply led
    let T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q+1)
    have hT : T ⊆ P := fun q hq => hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have h1 : 5^T.card ∣ ∏ q ∈ T,(q+1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact (pow_dvd_pow 5 (show 5 ≤ T.card by change ¬ T.card ≤ 4 at h; omega)).trans (h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT))
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (X.length + 4) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (X.length + 4) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  exact hpath.trans hRbound

theorem five_ledger {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (E : (2^m+1)*626*∏ p ∈ P,(p+1) = 2^(m+1)*625*∏ p ∈ P,p) :
    ¬5^5 ∣ ∏ p ∈ P,(p+1) := by
  intro hd
  have h1 := hd.trans (dvd_mul_left (∏ p ∈ P,(p+1)) ((2^m+1)*626))
  rw [E] at h1
  have h2 : 625 * 5 ∣ 625 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    simpa only [mul_left_comm, mul_assoc] using (show 625*5 ∣ 2^(m+1)*625*∏ p ∈ P,p from h1)
  have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
  · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
    omega
  · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
    have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
    exact no5 (h5 ▸ hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem numeric :
    (1+1/(2:ℚ)^64)*(626/625) * (∏ p ∈ ([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ).toFinset, (1+1/(p:ℚ))) *
      ((2000:ℚ)/1998)^(([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ).length+4) * (2000/1996) < 2 := by
  decide +kernel

theorem exclusion {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (h4 : padicValNat 2 n % 4=2) (hm : 64 ≤ padicValNat 2 n) : ¬5 ∣ padicValNat 2 n := by
  classical
  intro h5
  let possible : List ℕ := [3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993]
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ))
  have hzn : 5 ∣ n := (dvd_pow_self 5 two_ne_zero).trans ((hS 5).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
    exact hr5 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  change (2^m+1)*(1+5^4)*∏ p ∈ P,(p+1) = 2^(m+1)*5^4*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have no5 : 5 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self _)
  have hcl := small_candidates hP no5 (source_rules hP E h4 h5)
  obtain ⟨s1,_,s3,_⟩ := facts hP (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num)) E
  have hns : ∀ {q : ℕ}, q ≠ 5 → q ∉ ({5} : Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  have htail := upper_tail (X:=possible) (N:=1999) (by decide) hP
    (fun c hc hc2 hc5 => s1 c hc hc2 (hns hc5))
    (fun c hc hc2 hc5 => s3 c hc hc2 (hns hc5)) (five_ledger hP no5 E) hcl
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have hsmall : ∏ p ∈ P.filter (fun p => p ∈ possible), W p ≤ ∏ p ∈ possible.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have hbal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(626/625)*(∏ p ∈ P, W p)=2 at hbal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ possible) W] at hbal
  have hm64 : (1:ℚ)/2^m ≤ 1/2^64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have ht : ∏ p ∈ P.filter (fun p => p ∉ possible), W p ≤
      ((2000:ℚ)/1998)^(possible.length+4) * (2000/1996) := by
    convert htail using 1 <;> norm_num
  have hlow : (1+1/(2:ℚ)^m)*(626/625) ≤ (1+1/(2:ℚ)^64)*(626/625) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hnonneg : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have hle := mul_le_mul hlow (mul_le_mul hsmall ht (Finset.prod_nonneg fun p _ => hnonneg p)
      (Finset.prod_nonneg fun p _ => hnonneg p))
      (mul_nonneg (Finset.prod_nonneg fun p _ => hnonneg p) (Finset.prod_nonneg fun p _ => hnonneg p))
      (by norm_num)
  rw [hbal] at hle
  exact (not_lt_of_ge hle) (by simpa only [W,possible,mul_assoc] using numeric)


end Erdos1052FiveDividesExclusion

/-!
Exact registered target: the 3-or-5-divides branch of the merged sieve reduction
by @adammcarter (PR #36612). Both cases are now excluded above exponent 128.
This footer follows the Wall6 certificate, W6 cancellation, and credited
FiveDividesExclusionCopied components in the assembled proof.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hS he h4 ha _ _ _ _ _ hsm
  exfalso
  rcases hsm with h3 | h5
  · obtain ⟨hP, h5P, E⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hS
    rw [he] at E
    norm_num only [show (5 : ℕ) ^ 4 = 625 by norm_num,
      show (1 : ℕ) + 625 = 626 by norm_num] at E
    have h12 : padicValNat 2 n % 12 = 6 := by
      simpa using
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_two_mod_four
          h3 (by norm_num : (3 : ℕ) % 2 = 1) h4
    exact Erdos1052W6Cancellation.excluded_branch h12 ha hP h5P E
  · exact Erdos1052FiveDividesExclusion.exclusion h hS he h4 (by omega) h5
