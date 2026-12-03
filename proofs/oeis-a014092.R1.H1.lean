import OMAReductions.R_oeis_a014092_R1
import Mathlib

-- READY step oeis-a014092.R1.H1 | PR 125940 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a014092

open OMA.S_oeis_a014092

set_option maxHeartbeats 8000000 in
theorem H1 : OMA.R_oeis_a014092_R1.H1 := by
  intro n hn h2 h
  interval_cases n
  · exact ⟨1, by norm_num⟩
  · exact absurd rfl (h 2 2 (by norm_num) (by norm_num))
  · exact ⟨2, by norm_num⟩
  · exact absurd rfl (h 3 3 (by norm_num) (by norm_num))
  · exact ⟨3, by norm_num⟩
  · exact absurd rfl (h 3 5 (by norm_num) (by norm_num))
  · exact ⟨4, by norm_num⟩
  · exact absurd rfl (h 3 7 (by norm_num) (by norm_num))
  · exact ⟨5, by norm_num⟩
  · exact absurd rfl (h 5 7 (by norm_num) (by norm_num))
  · exact ⟨6, by norm_num⟩
  · exact absurd rfl (h 3 11 (by norm_num) (by norm_num))
  · exact ⟨7, by norm_num⟩
  · exact absurd rfl (h 3 13 (by norm_num) (by norm_num))
  · exact ⟨8, by norm_num⟩
  · exact absurd rfl (h 5 13 (by norm_num) (by norm_num))
  · exact ⟨9, by norm_num⟩
  · exact absurd rfl (h 3 17 (by norm_num) (by norm_num))
  · exact ⟨10, by norm_num⟩
  · exact absurd rfl (h 3 19 (by norm_num) (by norm_num))
  · exact ⟨11, by norm_num⟩
  · exact absurd rfl (h 5 19 (by norm_num) (by norm_num))
  · exact ⟨12, by norm_num⟩
  · exact absurd rfl (h 3 23 (by norm_num) (by norm_num))
  · exact ⟨13, by norm_num⟩
  · exact absurd rfl (h 5 23 (by norm_num) (by norm_num))
  · exact ⟨14, by norm_num⟩
  · exact absurd rfl (h 7 23 (by norm_num) (by norm_num))
  · exact ⟨15, by norm_num⟩
  · exact absurd rfl (h 3 29 (by norm_num) (by norm_num))
  · exact ⟨16, by norm_num⟩
  · exact absurd rfl (h 3 31 (by norm_num) (by norm_num))
  · exact ⟨17, by norm_num⟩
  · exact absurd rfl (h 5 31 (by norm_num) (by norm_num))
  · exact ⟨18, by norm_num⟩
  · exact absurd rfl (h 7 31 (by norm_num) (by norm_num))
  · exact ⟨19, by norm_num⟩
  · exact absurd rfl (h 3 37 (by norm_num) (by norm_num))
  · exact ⟨20, by norm_num⟩
  · exact absurd rfl (h 5 37 (by norm_num) (by norm_num))
  · exact ⟨21, by norm_num⟩
  · exact absurd rfl (h 3 41 (by norm_num) (by norm_num))
  · exact ⟨22, by norm_num⟩
  · exact absurd rfl (h 3 43 (by norm_num) (by norm_num))
  · exact ⟨23, by norm_num⟩
  · exact absurd rfl (h 5 43 (by norm_num) (by norm_num))
  · exact ⟨24, by norm_num⟩
  · exact absurd rfl (h 3 47 (by norm_num) (by norm_num))
  · exact ⟨25, by norm_num⟩
  · exact absurd rfl (h 5 47 (by norm_num) (by norm_num))
  · exact ⟨26, by norm_num⟩
  · exact absurd rfl (h 7 47 (by norm_num) (by norm_num))
  · exact ⟨27, by norm_num⟩
  · exact absurd rfl (h 3 53 (by norm_num) (by norm_num))
  · exact ⟨28, by norm_num⟩
  · exact absurd rfl (h 5 53 (by norm_num) (by norm_num))
  · exact ⟨29, by norm_num⟩
  · exact absurd rfl (h 7 53 (by norm_num) (by norm_num))
  · exact ⟨30, by norm_num⟩
  · exact absurd rfl (h 3 59 (by norm_num) (by norm_num))
  · exact ⟨31, by norm_num⟩
  · exact absurd rfl (h 3 61 (by norm_num) (by norm_num))
  · exact ⟨32, by norm_num⟩
  · exact absurd rfl (h 5 61 (by norm_num) (by norm_num))
  · exact ⟨33, by norm_num⟩
  · exact absurd rfl (h 7 61 (by norm_num) (by norm_num))
  · exact ⟨34, by norm_num⟩
  · exact absurd rfl (h 3 67 (by norm_num) (by norm_num))
  · exact ⟨35, by norm_num⟩
  · exact absurd rfl (h 5 67 (by norm_num) (by norm_num))
  · exact ⟨36, by norm_num⟩
  · exact absurd rfl (h 3 71 (by norm_num) (by norm_num))
  · exact ⟨37, by norm_num⟩
  · exact absurd rfl (h 3 73 (by norm_num) (by norm_num))
  · exact ⟨38, by norm_num⟩
  · exact absurd rfl (h 5 73 (by norm_num) (by norm_num))
  · exact ⟨39, by norm_num⟩
  · exact absurd rfl (h 7 73 (by norm_num) (by norm_num))
  · exact ⟨40, by norm_num⟩
  · exact absurd rfl (h 3 79 (by norm_num) (by norm_num))
  · exact ⟨41, by norm_num⟩
  · exact absurd rfl (h 5 79 (by norm_num) (by norm_num))
  · exact ⟨42, by norm_num⟩
  · exact absurd rfl (h 3 83 (by norm_num) (by norm_num))
  · exact ⟨43, by norm_num⟩
  · exact absurd rfl (h 5 83 (by norm_num) (by norm_num))
  · exact ⟨44, by norm_num⟩
  · exact absurd rfl (h 7 83 (by norm_num) (by norm_num))
  · exact ⟨45, by norm_num⟩
  · exact absurd rfl (h 3 89 (by norm_num) (by norm_num))
  · exact ⟨46, by norm_num⟩
  · exact absurd rfl (h 5 89 (by norm_num) (by norm_num))
  · exact ⟨47, by norm_num⟩
  · exact absurd rfl (h 7 89 (by norm_num) (by norm_num))
  · exact ⟨48, by norm_num⟩
  · exact absurd rfl (h 19 79 (by norm_num) (by norm_num))
  · exact ⟨49, by norm_num⟩
  · exact absurd rfl (h 3 97 (by norm_num) (by norm_num))
  · exact ⟨50, by norm_num⟩
  · exact absurd rfl (h 5 97 (by norm_num) (by norm_num))
  · exact ⟨51, by norm_num⟩
  · exact absurd rfl (h 3 101 (by norm_num) (by norm_num))
  · exact ⟨52, by norm_num⟩
  · exact absurd rfl (h 3 103 (by norm_num) (by norm_num))
  · exact ⟨53, by norm_num⟩
  · exact absurd rfl (h 5 103 (by norm_num) (by norm_num))
  · exact ⟨54, by norm_num⟩
  · exact absurd rfl (h 3 107 (by norm_num) (by norm_num))
  · exact ⟨55, by norm_num⟩
  · exact absurd rfl (h 3 109 (by norm_num) (by norm_num))
  · exact ⟨56, by norm_num⟩
  · exact absurd rfl (h 5 109 (by norm_num) (by norm_num))
  · exact ⟨57, by norm_num⟩
  · exact absurd rfl (h 3 113 (by norm_num) (by norm_num))
  · exact ⟨58, by norm_num⟩
  · exact absurd rfl (h 5 113 (by norm_num) (by norm_num))
  · exact ⟨59, by norm_num⟩
  · exact absurd rfl (h 7 113 (by norm_num) (by norm_num))
  · exact ⟨60, by norm_num⟩
  · exact absurd rfl (h 13 109 (by norm_num) (by norm_num))
  · exact ⟨61, by norm_num⟩
  · exact absurd rfl (h 11 113 (by norm_num) (by norm_num))
  · exact ⟨62, by norm_num⟩
  · exact absurd rfl (h 13 113 (by norm_num) (by norm_num))
  · exact ⟨63, by norm_num⟩
  · exact absurd rfl (h 19 109 (by norm_num) (by norm_num))
  · exact ⟨64, by norm_num⟩
  · exact absurd rfl (h 3 127 (by norm_num) (by norm_num))
  · exact ⟨65, by norm_num⟩
  · exact absurd rfl (h 5 127 (by norm_num) (by norm_num))
  · exact ⟨66, by norm_num⟩
  · exact absurd rfl (h 3 131 (by norm_num) (by norm_num))
  · exact ⟨67, by norm_num⟩
  · exact absurd rfl (h 5 131 (by norm_num) (by norm_num))
  · exact ⟨68, by norm_num⟩
  · exact absurd rfl (h 7 131 (by norm_num) (by norm_num))
  · exact ⟨69, by norm_num⟩
  · exact absurd rfl (h 3 137 (by norm_num) (by norm_num))
  · exact ⟨70, by norm_num⟩
  · exact absurd rfl (h 3 139 (by norm_num) (by norm_num))
  · exact ⟨71, by norm_num⟩
  · exact absurd rfl (h 5 139 (by norm_num) (by norm_num))
  · exact ⟨72, by norm_num⟩
  · exact absurd rfl (h 7 139 (by norm_num) (by norm_num))
  · exact ⟨73, by norm_num⟩
  · exact absurd rfl (h 11 137 (by norm_num) (by norm_num))
  · exact ⟨74, by norm_num⟩
  · exact absurd rfl (h 11 139 (by norm_num) (by norm_num))
  · exact ⟨75, by norm_num⟩
  · exact absurd rfl (h 3 149 (by norm_num) (by norm_num))
  · exact ⟨76, by norm_num⟩
  · exact absurd rfl (h 3 151 (by norm_num) (by norm_num))
  · exact ⟨77, by norm_num⟩
  · exact absurd rfl (h 5 151 (by norm_num) (by norm_num))
  · exact ⟨78, by norm_num⟩
  · exact absurd rfl (h 7 151 (by norm_num) (by norm_num))
  · exact ⟨79, by norm_num⟩
  · exact absurd rfl (h 3 157 (by norm_num) (by norm_num))
  · exact ⟨80, by norm_num⟩
  · exact absurd rfl (h 5 157 (by norm_num) (by norm_num))
  · exact ⟨81, by norm_num⟩
  · exact absurd rfl (h 7 157 (by norm_num) (by norm_num))
  · exact ⟨82, by norm_num⟩
  · exact absurd rfl (h 3 163 (by norm_num) (by norm_num))
  · exact ⟨83, by norm_num⟩
  · exact absurd rfl (h 5 163 (by norm_num) (by norm_num))
  · exact ⟨84, by norm_num⟩
  · exact absurd rfl (h 3 167 (by norm_num) (by norm_num))
  · exact ⟨85, by norm_num⟩
  · exact absurd rfl (h 5 167 (by norm_num) (by norm_num))
  · exact ⟨86, by norm_num⟩
  · exact absurd rfl (h 7 167 (by norm_num) (by norm_num))
  · exact ⟨87, by norm_num⟩
  · exact absurd rfl (h 3 173 (by norm_num) (by norm_num))
  · exact ⟨88, by norm_num⟩
  · exact absurd rfl (h 5 173 (by norm_num) (by norm_num))
  · exact ⟨89, by norm_num⟩
  · exact absurd rfl (h 7 173 (by norm_num) (by norm_num))
  · exact ⟨90, by norm_num⟩
  · exact absurd rfl (h 3 179 (by norm_num) (by norm_num))
  · exact ⟨91, by norm_num⟩
  · exact absurd rfl (h 3 181 (by norm_num) (by norm_num))
  · exact ⟨92, by norm_num⟩
  · exact absurd rfl (h 5 181 (by norm_num) (by norm_num))
  · exact ⟨93, by norm_num⟩
  · exact absurd rfl (h 7 181 (by norm_num) (by norm_num))
  · exact ⟨94, by norm_num⟩
  · exact absurd rfl (h 11 179 (by norm_num) (by norm_num))
  · exact ⟨95, by norm_num⟩
  · exact absurd rfl (h 11 181 (by norm_num) (by norm_num))
  · exact ⟨96, by norm_num⟩
  · exact absurd rfl (h 3 191 (by norm_num) (by norm_num))
  · exact ⟨97, by norm_num⟩
  · exact absurd rfl (h 3 193 (by norm_num) (by norm_num))
  · exact ⟨98, by norm_num⟩
  · exact absurd rfl (h 5 193 (by norm_num) (by norm_num))
  · exact ⟨99, by norm_num⟩
  · exact absurd rfl (h 3 197 (by norm_num) (by norm_num))
  · exact ⟨100, by norm_num⟩
  · exact absurd rfl (h 3 199 (by norm_num) (by norm_num))
  · exact ⟨101, by norm_num⟩
  · exact absurd rfl (h 5 199 (by norm_num) (by norm_num))
  · exact ⟨102, by norm_num⟩
  · exact absurd rfl (h 7 199 (by norm_num) (by norm_num))
  · exact ⟨103, by norm_num⟩
  · exact absurd rfl (h 11 197 (by norm_num) (by norm_num))
  · exact ⟨104, by norm_num⟩
  · exact absurd rfl (h 11 199 (by norm_num) (by norm_num))
  · exact ⟨105, by norm_num⟩
  · exact absurd rfl (h 13 199 (by norm_num) (by norm_num))
  · exact ⟨106, by norm_num⟩
  · exact absurd rfl (h 3 211 (by norm_num) (by norm_num))
  · exact ⟨107, by norm_num⟩
  · exact absurd rfl (h 5 211 (by norm_num) (by norm_num))
  · exact ⟨108, by norm_num⟩
  · exact absurd rfl (h 7 211 (by norm_num) (by norm_num))
  · exact ⟨109, by norm_num⟩
  · exact absurd rfl (h 23 197 (by norm_num) (by norm_num))
  · exact ⟨110, by norm_num⟩
  · exact absurd rfl (h 11 211 (by norm_num) (by norm_num))
  · exact ⟨111, by norm_num⟩
  · exact absurd rfl (h 13 211 (by norm_num) (by norm_num))
  · exact ⟨112, by norm_num⟩
  · exact absurd rfl (h 3 223 (by norm_num) (by norm_num))
  · exact ⟨113, by norm_num⟩
  · exact absurd rfl (h 5 223 (by norm_num) (by norm_num))
  · exact ⟨114, by norm_num⟩
  · exact absurd rfl (h 3 227 (by norm_num) (by norm_num))
  · exact ⟨115, by norm_num⟩
  · exact absurd rfl (h 3 229 (by norm_num) (by norm_num))
  · exact ⟨116, by norm_num⟩
  · exact absurd rfl (h 5 229 (by norm_num) (by norm_num))
  · exact ⟨117, by norm_num⟩
  · exact absurd rfl (h 3 233 (by norm_num) (by norm_num))
  · exact ⟨118, by norm_num⟩
  · exact absurd rfl (h 5 233 (by norm_num) (by norm_num))
  · exact ⟨119, by norm_num⟩
  · exact absurd rfl (h 7 233 (by norm_num) (by norm_num))
  · exact ⟨120, by norm_num⟩
  · exact absurd rfl (h 3 239 (by norm_num) (by norm_num))
  · exact ⟨121, by norm_num⟩
  · exact absurd rfl (h 3 241 (by norm_num) (by norm_num))
  · exact ⟨122, by norm_num⟩
  · exact absurd rfl (h 5 241 (by norm_num) (by norm_num))
  · exact ⟨123, by norm_num⟩
  · exact absurd rfl (h 7 241 (by norm_num) (by norm_num))
  · exact ⟨124, by norm_num⟩
  · exact absurd rfl (h 11 239 (by norm_num) (by norm_num))
  · exact ⟨125, by norm_num⟩
  · exact absurd rfl (h 11 241 (by norm_num) (by norm_num))
  · exact ⟨126, by norm_num⟩
  · exact absurd rfl (h 3 251 (by norm_num) (by norm_num))
  · exact ⟨127, by norm_num⟩
  · exact absurd rfl (h 5 251 (by norm_num) (by norm_num))
  · exact ⟨128, by norm_num⟩
  · exact absurd rfl (h 7 251 (by norm_num) (by norm_num))
  · exact ⟨129, by norm_num⟩
  · exact absurd rfl (h 3 257 (by norm_num) (by norm_num))
  · exact ⟨130, by norm_num⟩
  · exact absurd rfl (h 5 257 (by norm_num) (by norm_num))
  · exact ⟨131, by norm_num⟩
  · exact absurd rfl (h 7 257 (by norm_num) (by norm_num))
  · exact ⟨132, by norm_num⟩
  · exact absurd rfl (h 3 263 (by norm_num) (by norm_num))
  · exact ⟨133, by norm_num⟩
  · exact absurd rfl (h 5 263 (by norm_num) (by norm_num))
  · exact ⟨134, by norm_num⟩
  · exact absurd rfl (h 7 263 (by norm_num) (by norm_num))
  · exact ⟨135, by norm_num⟩
  · exact absurd rfl (h 3 269 (by norm_num) (by norm_num))
  · exact ⟨136, by norm_num⟩
  · exact absurd rfl (h 3 271 (by norm_num) (by norm_num))
  · exact ⟨137, by norm_num⟩
  · exact absurd rfl (h 5 271 (by norm_num) (by norm_num))
  · exact ⟨138, by norm_num⟩
  · exact absurd rfl (h 7 271 (by norm_num) (by norm_num))
  · exact ⟨139, by norm_num⟩
  · exact absurd rfl (h 3 277 (by norm_num) (by norm_num))
  · exact ⟨140, by norm_num⟩
  · exact absurd rfl (h 5 277 (by norm_num) (by norm_num))
  · exact ⟨141, by norm_num⟩
  · exact absurd rfl (h 3 281 (by norm_num) (by norm_num))
  · exact ⟨142, by norm_num⟩
  · exact absurd rfl (h 3 283 (by norm_num) (by norm_num))
  · exact ⟨143, by norm_num⟩
  · exact absurd rfl (h 5 283 (by norm_num) (by norm_num))
  · exact ⟨144, by norm_num⟩
  · exact absurd rfl (h 7 283 (by norm_num) (by norm_num))
  · exact ⟨145, by norm_num⟩
  · exact absurd rfl (h 11 281 (by norm_num) (by norm_num))
  · exact ⟨146, by norm_num⟩
  · exact absurd rfl (h 11 283 (by norm_num) (by norm_num))
  · exact ⟨147, by norm_num⟩
  · exact absurd rfl (h 3 293 (by norm_num) (by norm_num))
  · exact ⟨148, by norm_num⟩
  · exact absurd rfl (h 5 293 (by norm_num) (by norm_num))
  · exact ⟨149, by norm_num⟩
  · exact absurd rfl (h 7 293 (by norm_num) (by norm_num))
  · exact ⟨150, by norm_num⟩
  · exact absurd rfl (h 19 283 (by norm_num) (by norm_num))
  · exact ⟨151, by norm_num⟩
  · exact absurd rfl (h 11 293 (by norm_num) (by norm_num))
  · exact ⟨152, by norm_num⟩
  · exact absurd rfl (h 13 293 (by norm_num) (by norm_num))
  · exact ⟨153, by norm_num⟩
  · exact absurd rfl (h 31 277 (by norm_num) (by norm_num))
  · exact ⟨154, by norm_num⟩
  · exact absurd rfl (h 3 307 (by norm_num) (by norm_num))
  · exact ⟨155, by norm_num⟩
  · exact absurd rfl (h 5 307 (by norm_num) (by norm_num))
  · exact ⟨156, by norm_num⟩
  · exact absurd rfl (h 3 311 (by norm_num) (by norm_num))
  · exact ⟨157, by norm_num⟩
  · exact absurd rfl (h 3 313 (by norm_num) (by norm_num))
  · exact ⟨158, by norm_num⟩
  · exact absurd rfl (h 5 313 (by norm_num) (by norm_num))
  · exact ⟨159, by norm_num⟩
  · exact absurd rfl (h 3 317 (by norm_num) (by norm_num))
  · exact ⟨160, by norm_num⟩
  · exact absurd rfl (h 5 317 (by norm_num) (by norm_num))
  · exact ⟨161, by norm_num⟩
  · exact absurd rfl (h 7 317 (by norm_num) (by norm_num))
  · exact ⟨162, by norm_num⟩
  · exact absurd rfl (h 13 313 (by norm_num) (by norm_num))
  · exact ⟨163, by norm_num⟩
  · exact absurd rfl (h 11 317 (by norm_num) (by norm_num))
  · exact ⟨164, by norm_num⟩
  · exact absurd rfl (h 13 317 (by norm_num) (by norm_num))
  · exact ⟨165, by norm_num⟩
  · exact absurd rfl (h 19 313 (by norm_num) (by norm_num))
  · exact ⟨166, by norm_num⟩
  · exact absurd rfl (h 3 331 (by norm_num) (by norm_num))
  · exact ⟨167, by norm_num⟩
  · exact absurd rfl (h 5 331 (by norm_num) (by norm_num))
  · exact ⟨168, by norm_num⟩
  · exact absurd rfl (h 7 331 (by norm_num) (by norm_num))
  · exact ⟨169, by norm_num⟩
  · exact absurd rfl (h 3 337 (by norm_num) (by norm_num))
  · exact ⟨170, by norm_num⟩
  · exact absurd rfl (h 5 337 (by norm_num) (by norm_num))
  · exact ⟨171, by norm_num⟩
  · exact absurd rfl (h 7 337 (by norm_num) (by norm_num))
  · exact ⟨172, by norm_num⟩
  · exact absurd rfl (h 29 317 (by norm_num) (by norm_num))
  · exact ⟨173, by norm_num⟩
  · exact absurd rfl (h 11 337 (by norm_num) (by norm_num))
  · exact ⟨174, by norm_num⟩
  · exact absurd rfl (h 3 347 (by norm_num) (by norm_num))
  · exact ⟨175, by norm_num⟩
  · exact absurd rfl (h 3 349 (by norm_num) (by norm_num))
  · exact ⟨176, by norm_num⟩
  · exact absurd rfl (h 5 349 (by norm_num) (by norm_num))
  · exact ⟨177, by norm_num⟩
  · exact absurd rfl (h 3 353 (by norm_num) (by norm_num))
  · exact ⟨178, by norm_num⟩
  · exact absurd rfl (h 5 353 (by norm_num) (by norm_num))
  · exact ⟨179, by norm_num⟩
  · exact absurd rfl (h 7 353 (by norm_num) (by norm_num))
  · exact ⟨180, by norm_num⟩
  · exact absurd rfl (h 3 359 (by norm_num) (by norm_num))
  · exact ⟨181, by norm_num⟩
  · exact absurd rfl (h 5 359 (by norm_num) (by norm_num))
  · exact ⟨182, by norm_num⟩
  · exact absurd rfl (h 7 359 (by norm_num) (by norm_num))
  · exact ⟨183, by norm_num⟩
  · exact absurd rfl (h 19 349 (by norm_num) (by norm_num))
  · exact ⟨184, by norm_num⟩
  · exact absurd rfl (h 3 367 (by norm_num) (by norm_num))
  · exact ⟨185, by norm_num⟩
  · exact absurd rfl (h 5 367 (by norm_num) (by norm_num))
  · exact ⟨186, by norm_num⟩
  · exact absurd rfl (h 7 367 (by norm_num) (by norm_num))
  · exact ⟨187, by norm_num⟩
  · exact absurd rfl (h 3 373 (by norm_num) (by norm_num))
  · exact ⟨188, by norm_num⟩
  · exact absurd rfl (h 5 373 (by norm_num) (by norm_num))
  · exact ⟨189, by norm_num⟩
  · exact absurd rfl (h 7 373 (by norm_num) (by norm_num))
  · exact ⟨190, by norm_num⟩
  · exact absurd rfl (h 3 379 (by norm_num) (by norm_num))
  · exact ⟨191, by norm_num⟩
  · exact absurd rfl (h 5 379 (by norm_num) (by norm_num))
  · exact ⟨192, by norm_num⟩
  · exact absurd rfl (h 3 383 (by norm_num) (by norm_num))
  · exact ⟨193, by norm_num⟩
  · exact absurd rfl (h 5 383 (by norm_num) (by norm_num))
  · exact ⟨194, by norm_num⟩
  · exact absurd rfl (h 7 383 (by norm_num) (by norm_num))
  · exact ⟨195, by norm_num⟩
  · exact absurd rfl (h 3 389 (by norm_num) (by norm_num))
  · exact ⟨196, by norm_num⟩
  · exact absurd rfl (h 5 389 (by norm_num) (by norm_num))
  · exact ⟨197, by norm_num⟩
  · exact absurd rfl (h 7 389 (by norm_num) (by norm_num))
  · exact ⟨198, by norm_num⟩
  · exact absurd rfl (h 19 379 (by norm_num) (by norm_num))
  · exact ⟨199, by norm_num⟩
  · exact absurd rfl (h 3 397 (by norm_num) (by norm_num))

end LB5a014092

theorem OMA.solution : OMA.R_oeis_a014092_R1.H1 := LB5a014092.H1
