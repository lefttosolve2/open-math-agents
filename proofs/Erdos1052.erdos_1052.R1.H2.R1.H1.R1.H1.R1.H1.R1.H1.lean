import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Fermat

/-! No unitary perfect number has 3 as its only repeated odd prime with exponent five.
The balance forces 61 and 31 and gives a budget of five factors of three.
Analytic path bounds turn the remaining unlimited support into finite search.
The path argument builds on the ancestor reductions and the methods of PRs
42246 and 43638. The compact certificate encodes each checked subtree as a
stream of cutoffs and child primes. Every entry is audited by the kernel. -/

/- Divisor hints for the exponent-five certificates. Every candidate rejected
by this test has a verified nontrivial proper divisor. -/
namespace FiveArith
def hints (k : ℕ) : ℕ := (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 257 else 126928166903862985130902556499699827) else (if k < 3 then 352893324896725289193404383723609 else 2809684066345477146858929350614577)) else (if k < 6 then (if k < 5 then 17568916797064001 else 1616580387357433422324685866997635672603414821) else (if k < 7 then 90059724556599883120280027 else 507619355024348011049022689))) else (if k < 12 then (if k < 10 then (if k < 9 then 362783850562251006477836293 else 39809771177025946699) else (if k < 11 then 4574198928281174430271997 else 345646873042330424625552827021)) else (if k < 14 then (if k < 13 then 471802416750165527617637674853591 else 41152866781022154790785581315971080817474090001) else (if k < 15 then 54353493550090854539879 else 20365804684742884916974703027)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 1900093054194637910248224607807903480411 else 382865763854971643657623675965746329363253) else (if k < 19 then 3275087554490073682824457726849651009 else 17707205262992071)) else (if k < 22 then (if k < 21 then 12199495435117563807405917385547 else 12982203255580526323) else (if k < 23 then 13991703968157816463590540108191 else 140550034418618250896089))) else (if k < 28 then (if k < 26 then (if k < 25 then 466853576950732684466811873119509 else 1463104750860136516980269255890252599421365834497) else (if k < 27 then 135874595200873403030481432602463243335876429443 else 7711905741299704869639802084259664557)) else (if k < 30 then (if k < 29 then 225872379386256005653 else 3525914966476299101) else (if k < 31 then 3849125421522869296880008398313 else 52330117108865965903))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 3002992000111008445164346859359249 else 272800583151874749859) else (if k < 35 then 8309320334019861137588419730453423 else 591943748598707227515682328273033865553)) else (if k < 38 then (if k < 37 then 17571839419547579 else 67784888231533381696127799675817) else (if k < 39 then 816768461492276588451962364386286313213164851532283 else 10021368412956420721))) else (if k < 44 then (if k < 42 then (if k < 41 then 1612702218329821999949 else 58101506484647787998054064647) else (if k < 43 then 147266292291733 else 5816182248376444528652943757727881)) else (if k < 46 then (if k < 45 then 1358309052109276201330942905146932649 else 560021980042534769014633552274063) else (if k < 47 then 490943081901960404898560800454657401988299987 else 517802216290588751490113976847)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 1949313199459 else 8966645835964507712557920661) else (if k < 51 then 3646806716339906598559 else 722932919652288205461357931)) else (if k < 54 then (if k < 53 then 4807529473251460105804841917 else 422095260008988257677) else (if k < 55 then 535593843939106956627737 else 53137216070177393436233684283173839))) else (if k < 60 then (if k < 58 then (if k < 57 then 95634419074036021991660759 else 25958475677913575773629586329069644591077) else (if k < 59 then 229771185207154022228759075006208901 else 1649367454786816044666089490723361847)) else (if k < 62 then (if k < 61 then 132540633152746996353408793861351 else 127009102415645880394946067131) else (if k < 63 then 71335699578546269 else 95733786637363662538229)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 153159812461910978486117 else 534119141332633) else (if k < 67 then 683626390091 else 73095545099070157940238838260961)) else (if k < 70 then (if k < 69 then 98521063551345138709 else 2792281639182264953) else (if k < 71 then 41006819229809063381 else 1254202866155329721))) else (if k < 76 then (if k < 74 then (if k < 73 then 7943655569406493548887119681 else 266129946659048774558657) else (if k < 75 then 147578600415834537876764518001529938363348821 else 538046577053550881)) else (if k < 78 then (if k < 77 then 4690474124295542063060153310523 else 172253933853017841445569683476686277) else (if k < 79 then 405789436632688226123716159628161 else 4249086131309813)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 34951702035897598319 else 621930356122871419786779343) else (if k < 83 then 1114100088016615367 else 497470021013279099789)) else (if k < 86 then (if k < 85 then 38936832024598174838391041 else 136203266642203374742360782357667) else (if k < 87 then 126054306625491511 else 513162401262151))) else (if k < 92 then (if k < 90 then (if k < 89 then 35117896641127936908539 else 28565527468214490720243520813961) else (if k < 91 then 4385737825158591431317 else 62335089578039967613)) else (if k < 94 then (if k < 93 then 594703559695343985145866550312933 else 1299493900286282893750524823) else (if k < 95 then 96768618415951836185023504264453 else 150826995203432109137459278387))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 17261416416235921 else 31861874271967401684955731191) else (if k < 99 then 8934503635702479986497 else 3271966116333682404062600390325497)) else (if k < 102 then (if k < 101 then 148686995268717646233047 else 90863258669831742689764203808722395295997) else (if k < 103 then 3384653262484541352573610588069 else 351832240065865530151849))) else (if k < 108 then (if k < 106 then (if k < 105 then 7454003 else 1487930233) else (if k < 107 then 15635224829420344258619535689363488355065781 else 24185391100331881860960422663)) else (if k < 110 then (if k < 109 then 1650031081523265551348312673073 else 25726774426785967762552275273835132109) else (if k < 111 then 749681325910729542554003560687 else 346335127065509)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 11851619084821426070777 else 151643336917875941543057711) else (if k < 115 then 79560659960153754825166513 else 34794955427871483592716599)) else (if k < 118 then (if k < 117 then 1746929348965716737 else 1652418065899220807466079420713214199690797) else (if k < 119 then 23564198488027 else 69700257082751552266702528049387))) else (if k < 124 then (if k < 122 then (if k < 121 then 88128041629594277 else 39923208389509941355525271693404997) else (if k < 123 then 1309653898657689229300909412572202021 else 6112221610722669746872717)) else (if k < 126 then (if k < 125 then 139220184811117 else 1967801767188772696363551774265935125801) else (if k < 127 then 59154807007939 else 508572652953316923556066118446408068778395050237))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 3557302429896561472348301306343911 else 65227232740540929542912481416410586309865569353) else (if k < 131 then 82272880524308249 else 63258875543655788291)) else (if k < 134 then (if k < 133 then 674211960092244657446718848802051702053 else 1457346228695521605342359) else (if k < 135 then 2080144561123675681941849708983 else 2936895479736107))) else (if k < 140 then (if k < 138 then (if k < 137 then 254524536849957217 else 2912462873577557991329689) else (if k < 139 then 158192004281947 else 200711411056012908568192331)) else (if k < 142 then (if k < 141 then 1394510413669766166411635240083 else 552462530931619367323213) else (if k < 143 then 403465032024839186351866372934299803817390630328159120335183 else 13676359092040669871747)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 622915279357040822519 else 5086096512444889) else (if k < 147 then 4229717435360107159567436494571 else 1917108865206890261510437187)) else (if k < 150 then (if k < 149 then 7231930168075529639754233706911074225195935236363 else 34454763602405999) else (if k < 151 then 56894710958061260375632208536669 else 371406150295499039543094311106384513689))) else (if k < 156 then (if k < 154 then (if k < 153 then 1712587887280738478077 else 11791083319759687) else (if k < 155 then 4020238477479879270137 else 4281804531039052678560611830435920088751)) else (if k < 158 then (if k < 157 then 146396652641394621688937421119145452173939 else 57145144127096568770339819448177859) else (if k < 159 then 37861078108391899 else 376334191089114646923753571))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 911632834590885733477 else 31166472588691588361) else (if k < 163 then 6506649309549280096660424247581 else 117175267973733161324156069)) else (if k < 166 then (if k < 165 then 1990564533172854805911431 else 4476293657411772123818540512771) else (if k < 167 then 1390695337317722651 else 581794480722510800743368154901))) else (if k < 172 then (if k < 170 then (if k < 169 then 10228365824797013 else 51096746931897328243) else (if k < 171 then 1834682467957278972196817938303 else 84028678418467417)) else (if k < 174 then (if k < 173 then 12049053222791898133 else 4066480632287) else (if k < 175 then 3819564798264089697477162515543 else 14737461049)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 32097805381 else 1333922998224874871775080383955692787579) else (if k < 179 then 637534954046252613406219 else 15482661868294873823)) else (if k < 182 then (if k < 181 then 3419837047334846783266743475801 else 265939160666237647) else (if k < 183 then 1118429841019 else 13605283126448868501255417047))) else (if k < 188 then (if k < 186 then (if k < 185 then 4081398299323 else 56548214812777226915198241525202587447679) else (if k < 187 then 14790172818686436601 else 24915969623404469738237)) else (if k < 190 then (if k < 189 then 592602295764629401 else 635351527451) else (if k < 191 then 169222465120776242771 else 143083014660427720193204361922044757)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 8710269822791439613202702406448121521 else 1197678189736440337455264839457533) else (if k < 195 then 867238447939260801440959512454278313 else 1737482790248417)) else (if k < 198 then (if k < 197 then 2710866180332927 else 81001099603) else (if k < 199 then 903302304029673534257557044761 else 889550311645623326632033))) else (if k < 204 then (if k < 202 then (if k < 201 then 2453144772549659 else 1995934811879726761) else (if k < 203 then 80047497896257213153819087 else 88444341945365776261218383977724767935288058271)) else (if k < 206 then (if k < 205 then 1790641957943828480129 else 569) else (if k < 207 then 3618729233272098490547141 else 112017389309075120969743)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 781947770121880499826521585604285607 else 245578135475909977284291371670046721341) else (if k < 211 then 464901517647770019482774982275756104130777 else 84226478981579494789)) else (if k < 214 then (if k < 213 then 951071352698639106293 else 49110154580530748293890539017859) else (if k < 215 then 1302722630514917994528677198581613942735088887 else 7999974042878922228086617745203))) else (if k < 220 then (if k < 218 then (if k < 217 then 181885103806733567 else 457387593003537140323) else (if k < 219 then 1412264914708331 else 7684406202818495550934980329235414455789437477)) else (if k < 222 then (if k < 221 then 11437842156178935656075569498523467 else 317131245701) else (if k < 223 then 289897793 else 1261949895802327))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 2723078178989238150995283483043735840840781 else 730199451423406624501493) else (if k < 227 then 490403 else 13939768911004755503448601)) else (if k < 230 then (if k < 229 then 156646014974510710267 else 227871122983030554586583237) else (if k < 231 then 31793687303298705091 else 208982633932573193621302624341845687))) else (if k < 236 then (if k < 234 then (if k < 233 then 7275792199615963441849 else 286463180323389517826563753699) else (if k < 235 then 8228832787757621758508330151959 else 833328034600800668202771636577867)) else (if k < 238 then (if k < 237 then 14297419299859639 else 6986565206867876355600039061876339284431256403) else (if k < 239 then 10051870847113 else 33066889504169)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 6019039406829286603 else 15540770892923959522877113) else (if k < 243 then 145876246273898627073453909151 else 183643879122073)) else (if k < 246 then (if k < 245 then 9295448484004971667131175307 else 741106655072274962153783) else (if k < 247 then 8432233998980965344521071 else 617678177436389519897326680168409))) else (if k < 252 then (if k < 250 then (if k < 249 then 2256909117125104274868684760922069666562731 else 167977652020725317328310321) else (if k < 251 then 17321052615947238779718607 else 84559152376067382539)) else (if k < 254 then (if k < 253 then 31120823514397 else 651673513859247662150930213803121) else (if k < 255 then 127206395251340224887844351 else (if k < 256 then 479115662600123608554428027 else 347)))))))))
def retry (p : ℕ) : ℕ := (if p < 18685 then (if p < 1495 then (if p < 469 then (if p < 235 then (if p < 129 then (if p < 77 then (if p < 51 then (if p < 33 then (if p < 21 then 3 else 3) else (if p < 35 then 3 else (if p < 39 then 5 else 3))) else (if p < 57 then (if p < 55 then 3 else 5) else (if p < 65 then 3 else (if p < 69 then 5 else 3)))) else (if p < 95 then (if p < 87 then (if p < 85 then 7 else 5) else (if p < 91 then 3 else (if p < 93 then 7 else 3))) else (if p < 111 then (if p < 105 then 5 else 3) else (if p < 115 then 3 else (if p < 119 then 5 else 7))))) else (if p < 187 then (if p < 155 then (if p < 141 then (if p < 133 then 3 else 7) else (if p < 143 then 3 else (if p < 145 then 11 else 5))) else (if p < 161 then (if p < 159 then 5 else 3) else (if p < 165 then 7 else (if p < 183 then 3 else 3)))) else (if p < 215 then (if p < 203 then (if p < 201 then 11 else 3) else (if p < 205 then 7 else (if p < 209 then 5 else 11))) else (if p < 219 then (if p < 217 then 5 else 7) else (if p < 221 then 3 else (if p < 231 then 13 else 3)))))) else (if p < 335 then (if p < 291 then (if p < 265 then (if p < 253 then (if p < 237 then 5 else 3) else (if p < 255 then 11 else (if p < 259 then 3 else 7))) else (if p < 273 then (if p < 267 then 5 else 3) else (if p < 285 then 3 else (if p < 287 then 3 else 7)))) else (if p < 319 then (if p < 301 then (if p < 295 then 3 else 5) else (if p < 303 then 7 else (if p < 305 then 3 else 5))) else (if p < 323 then (if p < 321 then 11 else 3) else (if p < 327 then 17 else (if p < 329 then 3 else 7))))) else (if p < 415 then (if p < 395 then (if p < 341 then (if p < 339 then 5 else 3) else (if p < 377 then 11 else (if p < 381 then 13 else 3))) else (if p < 407 then (if p < 403 then 5 else 13) else (if p < 411 then 11 else (if p < 413 then 3 else 7)))) else (if p < 445 then (if p < 429 then (if p < 417 then 5 else 3) else (if p < 435 then 3 else (if p < 437 then 3 else 19))) else (if p < 451 then (if p < 447 then 5 else 3) else (if p < 453 then 11 else (if p < 455 then 3 else 5))))))) else (if p < 791 then (if p < 627 then (if p < 535 then (if p < 511 then (if p < 473 then (if p < 471 then 7 else 3) else (if p < 493 then 11 else (if p < 505 then 17 else 5))) else (if p < 517 then (if p < 515 then 7 else 5) else (if p < 519 then 11 else (if p < 527 then 3 else 17)))) else (if p < 583 then (if p < 551 then (if p < 543 then 5 else 3) else (if p < 559 then 19 else (if p < 561 then 13 else 3))) else (if p < 597 then (if p < 591 then 11 else 3) else (if p < 615 then 3 else (if p < 623 then 3 else 7))))) else (if p < 703 then (if p < 665 then (if p < 645 then (if p < 629 then 3 else 17) else (if p < 655 then 3 else (if p < 663 then 5 else 3))) else (if p < 679 then (if p < 671 then 5 else 11) else (if p < 689 then 7 else (if p < 695 then 13 else 5)))) else (if p < 763 then (if p < 713 then (if p < 707 then 19 else 7) else (if p < 745 then 23 else (if p < 755 then 5 else 5))) else (if p < 779 then (if p < 767 then 7 else 13) else (if p < 781 then 19 else (if p < 785 then 11 else 5)))))) else (if p < 1023 then (if p < 915 then (if p < 871 then (if p < 815 then (if p < 803 then 7 else 11) else (if p < 835 then 5 else (if p < 851 then 5 else 23))) else (if p < 895 then (if p < 885 then 13 else 3) else (if p < 903 then 5 else (if p < 905 then 3 else 5)))) else (if p < 965 then (if p < 935 then (if p < 923 then 3 else 13) else (if p < 943 then 5 else (if p < 959 then 23 else 7))) else (if p < 989 then (if p < 987 then 5 else 3) else (if p < 1007 then 23 else (if p < 1015 then 19 else 5))))) else (if p < 1247 then (if p < 1141 then (if p < 1045 then (if p < 1027 then 3 else 13) else (if p < 1081 then 5 else (if p < 1095 then 23 else 3))) else (if p < 1221 then (if p < 1207 then 7 else 17) else (if p < 1235 then 3 else (if p < 1243 then 5 else 11)))) else (if p < 1333 then (if p < 1261 then (if p < 1253 then 29 else 7) else (if p < 1311 then 13 else (if p < 1313 then 3 else 13))) else (if p < 1379 then (if p < 1343 then 31 else 17) else (if p < 1407 then 7 else (if p < 1491 then 3 else 3)))))))) else (if p < 4935 then (if p < 2923 then (if p < 2065 then (if p < 1751 then (if p < 1605 then (if p < 1507 then (if p < 1501 then 5 else 19) else (if p < 1517 then 11 else (if p < 1547 then 37 else 7))) else (if p < 1633 then (if p < 1615 then 3 else 5) else (if p < 1645 then 23 else (if p < 1743 then 5 else 3)))) else (if p < 1807 then (if p < 1771 then (if p < 1767 then 17 else 3) else (if p < 1785 then 7 else (if p < 1793 then 3 else 11))) else (if p < 2047 then (if p < 1853 then 13 else 17) else (if p < 2055 then 23 else (if p < 2059 then 3 else 29))))) else (if p < 2235 then (if p < 2167 then (if p < 2091 then (if p < 2067 then 5 else 3) else (if p < 2101 then 3 else (if p < 2163 then 11 else 3))) else (if p < 2185 then (if p < 2173 then 11 else 41) else (if p < 2201 then 5 else (if p < 2233 then 31 else 7)))) else (if p < 2407 then (if p < 2255 then (if p < 2247 then 3 else 3) else (if p < 2265 then 5 else (if p < 2291 then 3 else 29))) else (if p < 2431 then (if p < 2415 then 29 else 3) else (if p < 2627 then 11 else (if p < 2751 then 37 else 3)))))) else (if p < 3567 then (if p < 3081 then (if p < 3013 then (if p < 2983 then (if p < 2941 then 37 else 17) else (if p < 3003 then 19 else (if p < 3007 then 3 else 31))) else (if p < 3045 then (if p < 3043 then 23 else 17) else (if p < 3055 then 3 else (if p < 3071 then 5 else 37)))) else (if p < 3477 then (if p < 3403 then (if p < 3255 then 3 else 3) else (if p < 3431 then 41 else (if p < 3439 then 47 else 19))) else (if p < 3531 then (if p < 3503 then 3 else 31) else (if p < 3535 then 3 else (if p < 3551 then 5 else 53))))) else (if p < 4191 then (if p < 4047 then (if p < 3795 then (if p < 3633 then 3 else 3) else (if p < 3913 then 3 else (if p < 3955 then 7 else 5))) else (if p < 4087 then (if p < 4081 then 3 else 7) else (if p < 4123 then 61 else (if p < 4183 then 7 else 47)))) else (if p < 4403 then (if p < 4321 then (if p < 4223 then 3 else 41) else (if p < 4323 then 29 else (if p < 4371 then 3 else 3))) else (if p < 4503 then (if p < 4495 then 7 else 5) else (if p < 4505 then 3 else (if p < 4531 then 5 else 23))))))) else (if p < 9727 then (if p < 6955 then (if p < 6095 then (if p < 5771 then (if p < 5005 then (if p < 4991 then 3 else 7) else (if p < 5133 then 5 else (if p < 5587 then 3 else 37))) else (if p < 5871 then (if p < 5863 then 29 else 11) else (if p < 5883 then 3 else (if p < 5983 then 3 else 31)))) else (if p < 6681 then (if p < 6601 then (if p < 6123 then 5 else 3) else (if p < 6603 then 7 else (if p < 6643 then 3 else 7))) else (if p < 6715 then (if p < 6685 then 3 else 5) else (if p < 6837 then 5 else (if p < 6851 then 3 else 13))))) else (if p < 8635 then (if p < 7141 then (if p < 7003 then (if p < 6987 then 5 else 3) else (if p < 7093 then 47 else (if p < 7095 then 41 else 3))) else (if p < 8083 then (if p < 7221 then 37 else 3) else (if p < 8255 then 59 else (if p < 8383 then 5 else 83)))) else (if p < 8827 then (if p < 8671 then (if p < 8643 then 5 else 3) else (if p < 8695 then 13 else (if p < 8823 then 5 else 3))) else (if p < 9541 then (if p < 9471 then 7 else 3) else (if p < 9545 then 7 else (if p < 9635 then 5 else 5)))))) else (if p < 13287 then (if p < 11523 then (if p < 10047 then (if p < 9951 then (if p < 9867 then 71 else 3) else (if p < 9983 then 3 else (if p < 10011 then 67 else 3))) else (if p < 10921 then (if p < 10137 then 3 else 3) else (if p < 11005 then 67 else (if p < 11387 then 5 else 59)))) else (if p < 12191 then (if p < 11935 then (if p < 11543 then 3 else 7) else (if p < 11937 then 5 else (if p < 12183 then 3 else 3))) else (if p < 12255 then (if p < 12243 then 73 else 3) else (if p < 12727 then 3 else (if p < 13015 then 11 else 5))))) else (if p < 16511 then (if p < 14287 then (if p < 13983 then (if p < 13363 then 3 else 7) else (if p < 14065 then 3 else (if p < 14091 then 5 else 3))) else (if p < 15181 then (if p < 14351 then 7 else 113) else (if p < 15655 then 17 else (if p < 16383 then 5 else 3)))) else (if p < 17391 then (if p < 16851 then (if p < 16815 then 11 else 3) else (if p < 17017 then 3 else (if p < 17143 then 7 else 7))) else (if p < 17871 then (if p < 17535 then 3 else (if p < 17655 then 3 else 3)) else (if p < 17967 then 3 else (if p < 18105 then 3 else 3))))))))) else (if p < 316407 then (if p < 77691 then (if p < 37587 then (if p < 26367 then (if p < 22015 then (if p < 19227 then (if p < 18795 then (if p < 18721 then 5 else 97) else (if p < 19057 then 3 else (if p < 19135 then 17 else 5))) else (if p < 20091 then (if p < 19303 then 3 else 97) else (if p < 20377 then 3 else (if p < 22011 then 7 else 3)))) else (if p < 23735 then (if p < 23217 then (if p < 22351 then 5 else 7) else (if p < 23305 then 3 else (if p < 23485 then 5 else 5))) else (if p < 24511 then (if p < 24495 then 5 else 3) else (if p < 25441 then 127 else (if p < 26265 then 13 else 3))))) else (if p < 32361 then (if p < 28427 then (if p < 27853 then (if p < 26727 then 3 else 3) else (if p < 28105 then 7 else (if p < 28417 then 5 else 157))) else (if p < 30481 then (if p < 28495 then 7 else 5) else (if p < 31537 then 11 else (if p < 31647 then 11 else 3)))) else (if p < 33015 then (if p < 32763 then (if p < 32383 then 3 else 13) else (if p < 32767 then 3 else (if p < 32893 then 7 else 7))) else (if p < 33681 then (if p < 33043 then 3 else 173) else (if p < 34615 then 3 else (if p < 35295 then 5 else 3)))))) else (if p < 52671 then (if p < 45543 then (if p < 39721 then (if p < 39345 then (if p < 37887 then 3 else 3) else (if p < 39463 then 3 else (if p < 39565 then 19 else 5))) else (if p < 40467 then (if p < 39831 then 11 else 3) else (if p < 40755 then 3 else (if p < 43053 then 3 else 3)))) else (if p < 48513 then (if p < 45731 then (if p < 45551 then 3 else 11) else (if p < 47541 then 7 else (if p < 48127 then 3 else 17))) else (if p < 52095 then (if p < 48895 then 3 else 5) else (if p < 52323 then 3 else (if p < 52545 then 3 else 3))))) else (if p < 66045 then (if p < 57057 then (if p < 53835 then (if p < 52735 then 3 else 5) else (if p < 55735 then 3 else (if p < 56823 then 5 else 3))) else (if p < 64477 then (if p < 61567 then 3 else 11) else (if p < 65527 then 7 else (if p < 65773 then 7 else 17)))) else (if p < 73087 then (if p < 70015 then (if p < 68901 then 3 else 3) else (if p < 70455 then 5 else (if p < 70863 then 3 else 3))) else (if p < 75601 then (if p < 73185 then 7 else 3) else (if p < 75945 then 19 else (if p < 77287 then 3 else 7))))))) else (if p < 153295 then (if p < 106743 then (if p < 81613 then (if p < 79871 then (if p < 78991 then (if p < 78207 then 3 else 3) else (if p < 79097 then 11 else (if p < 79663 then 19 else 29))) else (if p < 80367 then (if p < 80095 then 11 else 5) else (if p < 81103 then 3 else (if p < 81473 then 11 else 7)))) else (if p < 97455 then (if p < 82731 then (if p < 82705 then 7 else 5) else (if p < 95215 then 3 else (if p < 97027 then 5 else 7))) else (if p < 104095 then (if p < 101787 then 3 else 3) else (if p < 105247 then 5 else (if p < 105343 then 17 else 7))))) else (if p < 125095 then (if p < 112763 then (if p < 107601 then (if p < 107535 then 3 else 3) else (if p < 111435 then 3 else (if p < 112423 then 3 else 19))) else (if p < 114271 then (if p < 113367 then 7 else 3) else (if p < 121927 then 229 else (if p < 123123 then 13 else 3)))) else (if p < 140911 then (if p < 129007 then (if p < 126463 then 5 else 17) else (if p < 131047 then 23 else (if p < 134461 then 7 else 43))) else (if p < 148335 then (if p < 145015 then 29 else 5) else (if p < 150997 then 3 else (if p < 151845 then 7 else 3)))))) else (if p < 212583 then (if p < 178815 then (if p < 158205 then (if p < 156415 then (if p < 154623 then 5 else 3) else (if p < 157795 then 5 else (if p < 158191 then 5 else 11))) else (if p < 163081 then (if p < 160735 then 3 else 5) else (if p < 165385 then 17 else (if p < 175305 then 5 else 3)))) else (if p < 192223 then (if p < 182903 then (if p < 182207 then 3 else 29) else (if p < 185845 then 7 else (if p < 188413 then 5 else 29))) else (if p < 205545 then (if p < 200887 then 19 else 19) else (if p < 208803 then 3 else (if p < 211255 then 3 else 5))))) else (if p < 246207 then (if p < 226803 then (if p < 219583 then (if p < 212591 then 3 else 19) else (if p < 225055 then 7 else (if p < 225515 then 5 else 5))) else (if p < 227283 then (if p < 227103 then 3 else 3) else (if p < 241045 then 3 else (if p < 242905 then 5 else 5)))) else (if p < 279807 then (if p < 263245 then (if p < 262095 then 3 else 3) else (if p < 264187 then 5 else (if p < 265683 then 7 else 3))) else (if p < 306111 then (if p < 281827 then 3 else 7) else (if p < 310387 then 3 else (if p < 312823 then 7 else 7)))))))) else (if p < 3145703 then (if p < 964183 then (if p < 525271 then (if p < 391935 then (if p < 349503 then (if p < 326163 then (if p < 320271 then 3 else 3) else (if p < 327745 then 3 else (if p < 336603 then 5 else 3))) else (if p < 365781 then (if p < 365041 then 3 else 17) else (if p < 376831 then 3 else (if p < 380335 then 7 else 5)))) else (if p < 447051 then (if p < 434527 then (if p < 411091 then 3 else 31) else (if p < 441123 then 31 else (if p < 444405 then 3 else 3))) else (if p < 453607 then (if p < 451055 then 3 else 5) else (if p < 457963 then 7 else (if p < 487807 then 11 else 23))))) else (if p < 803455 then (if p < 610863 then (if p < 598015 then (if p < 584511 then 61 else 3) else (if p < 601447 then 5 else (if p < 610671 then 7 else 3))) else (if p < 638871 then (if p < 612105 then 3 else 3) else (if p < 652647 then 3 else (if p < 780283 then 3 else 7)))) else (if p < 851455 then (if p < 836605 then (if p < 832767 then 5 else 3) else (if p < 843771 then 5 else (if p < 850367 then 3 else 7))) else (if p < 856387 then (if p < 855807 then 5 else 3) else (if p < 883311 then 7 else (if p < 907207 then 3 else 7)))))) else (if p < 1729231 then (if p < 1221271 then (if p < 1097215 then (if p < 1052983 then (if p < 1009983 then 11 else 3) else (if p < 1056511 then 37 else (if p < 1056767 then 31 else 53))) else (if p < 1203405 then (if p < 1169407 then 5 else 47) else (if p < 1207983 then 3 else (if p < 1219695 then 3 else 3)))) else (if p < 1488831 then (if p < 1277951 then (if p < 1253235 then 71 else 3) else (if p < 1303583 then 83 else (if p < 1463421 then 89 else 3))) else (if p < 1653981 then (if p < 1491487 then 3 else 67) else (if p < 1700701 then 3 else (if p < 1720383 then 89 else 3))))) else (if p < 2483103 then (if p < 1948863 then (if p < 1780683 then (if p < 1730811 then 7 else 3) else (if p < 1831881 then 3 else (if p < 1928263 then 3 else 97))) else (if p < 2025343 then (if p < 1969951 then 3 else 59) else (if p < 2341887 then 19 else (if p < 2342527 then 3 else 11)))) else (if p < 2795523 then (if p < 2589951 then (if p < 2502591 then 3 else 3) else (if p < 2606797 then 3 else (if p < 2646687 then 17 else 3))) else (if p < 3076095 then (if p < 3012607 then 3 else 13) else (if p < 3079815 then 3 else (if p < 3135423 then 3 else 3))))))) else (if p < 27211135 then (if p < 8396223 then (if p < 4425661 then (if p < 3553935 then (if p < 3330607 then (if p < 3289065 then 11 else 3) else (if p < 3358761 then 7 else (if p < 3440767 then 3 else 11))) else (if p < 3819445 then (if p < 3566845 then 3 else 5) else (if p < 4222911 then 5 else (if p < 4226943 then 3 else 3)))) else (if p < 5982207 then (if p < 4683007 then (if p < 4589347 then 17 else 7) else (if p < 4847843 then 7 else (if p < 4886011 then 7 else 13))) else (if p < 6802815 then (if p < 6427135 then 3 else 5) else (if p < 7057981 then 3 else (if p < 7200127 then 7 else 11))))) else (if p < 14432533 then (if p < 12304381 then (if p < 9763923 then (if p < 8452095 then 3 else 3) else (if p < 10098177 then 3 else (if p < 11705331 then 3 else 3))) else (if p < 13435135 then (if p < 12582883 then 19 else 19) else (if p < 13933311 then 5 else (if p < 13942635 then 3 else 3)))) else (if p < 19202907 then (if p < 15398845 then (if p < 14548991 then 19 else 17) else (if p < 16033495 then 5 else (if p < 18036735 then 5 else 3))) else (if p < 20054863 then (if p < 19789455 then 3 else 3) else (if p < 20368815 then 29 else (if p < 26058747 then 3 else 3)))))) else (if p < 148514307 then (if p < 44736505 then (if p < 39099391 then (if p < 32294847 then (if p < 29028683 then 5 else 37) else (if p < 36627943 then 3 else (if p < 39030783 then 11 else 3))) else (if p < 39576495 then (if p < 39228991 then 67 else 37) else (if p < 40500733 then 3 else (if p < 44522985 then 7 else 3)))) else (if p < 74940415 then (if p < 53180983 then (if p < 48094615 then 5 else 5) else (if p < 58190847 then 29 else (if p < 66584067 then 3 else 3))) else (if p < 90166011 then (if p < 78186423 then 5 else 3) else (if p < 92263335 then 3 else (if p < 135135231 then 3 else 3))))) else (if p < 615815761 then (if p < 297007711 then (if p < 214310895 then (if p < 158301055 then 3 else 5) else (if p < 268435455 then 3 else (if p < 288585311 then 3 else 7))) else (if p < 357848407 then (if p < 356630043 then 7 else 3) else (if p < 402538503 then 7 else (if p < 411390973 then 3 else 7)))) else (if p < 1256124067 then (if p < 634447803 then (if p < 616132095 then 11 else 3) else (if p < 779997855 then 3 else (if p < 1224733263 then 3 else 3))) else (if p < 5135334915 then (if p < 1272897535 then 11 else (if p < 1337020567 then 5 else 23)) else (if p < 5368732671 then 3 else (if p < 7390100991 then 3 else 3))))))))))
def comp (v : ℕ) : Bool :=
  let g := Nat.gcd v 3899961020841730776624599553164906938343998394951775472546516237434255768082350405
  let h := if g == 1 then Nat.gcd v (hints (v % 257)) else g
  let d := if h == v then retry v else h
  Nat.blt 1 d && Nat.blt d v && (v % d == 0)
end FiveArith
namespace FiveHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

abbrev comp := FiveArith.comp

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  root : (∃ r ∈ P, r % 3 = 2 ∧ r % 1024 = 1) ∨ ¬ 3^5 ∣ ∏ p ∈ P, (p+1)
  hm : 256 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem no_factor {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := no_factor hp _

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

def reserveOk (X : List ℕ) (S : ℕ) : Bool :=
  S % 243 == 0 && !(X.any fun p => p % 3 == 2 && p % 1024 == 1)

theorem reserve_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk X (succProd X) = true) : False := by
  simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases C.root with ⟨r,hr,h3,hm⟩ | hbudget
  · have hn : r ∉ X := by
      intro hin
      have he : (X.any fun p => p % 3 == 2 && p % 1024 == 1) = true :=
        List.any_eq_true.mpr ⟨r,hin,by simp [h3,hm]⟩
      simp_all
    have hd := prod_mul_dvd h.1 h.2.1 (T := {r}) (Finset.singleton_subset_iff.mpr hr)
        (fun q hq => (Finset.mem_singleton.mp hq) ▸ hn)
    rw [Finset.prod_singleton] at hd
    apply C.led
    have hshift : 3 ∣ r+1 := by omega
    exact (show 3 * 243 ∣ (r+1)*succProd X from
      Nat.mul_dvd_mul hshift (Nat.dvd_of_mod_eq_zero hc.1)).trans hd
  · apply hbudget
    have hsub : X.toFinset ⊆ P := fun q hq => h.1 q (List.mem_toFinset.mp hq)
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) hsub
    rw [succProd_eq h.2.1] at hprod
    exact (Nat.dvd_of_mod_eq_zero hc.1).trans hprod

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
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
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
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

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.mul_left _,hm⟩

set_option maxHeartbeats 1500000 in
theorem initial_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 256 ≤ padicValNat 2 n)
    (hc : (512 ∣ padicValNat 2 n) ∨ (padicValNat 2 n % 2 = 1)) :
    ∃ P, Ctx P (padicValNat 2 n) ∧ St P [31,61] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hc ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1+3^5 := by decide
  have h61 := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31 := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61 (by decide)
  have hcase : (∃ r ∈ P, r%3 = 2 ∧ r%1024 = 1) ∨ ¬ 3^5 ∣ ∏ p ∈ P, (p+1) := by
    rcases hc with hbig | hoddm
    · left
      obtain ⟨b,hb⟩ := hbig
      have hm3 : 2^m % 3 = 1 := by
        rw [hb, pow_mul, Nat.pow_mod (2^512) b 3]
        rw [show (2:ℕ)^512 % 3 = 1 by rw [show (512:ℕ) = 2*256 by decide, pow_mul, Nat.pow_mod (2^2) 256 3]; norm_num, one_pow]
        decide
      obtain ⟨r,hr,hd,hr3⟩ := mod_three_factor (2^m+1) (by omega)
      have hr2 : r ≠ 2 := by
        rintro rfl
        have he : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hd)
      have hrd : r ∣ (2^b)^(2^9)+1 := by
        rw [← pow_mul, Nat.mul_comm b]
        change r ∣ 2^(512*b)+1
        rwa [← hb]
      obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hrd
      norm_num at hk
      exact ⟨r,S2 r hr hr2 (hn3 (by omega)) hd,hr3,by omega⟩
    · right
      intro hd
      apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E (Finset.Subset.rfl)
      change 3 * 3^5 ∣ (2^m+1) * ∏ p ∈ P, (p+1)
      exact Nat.mul_dvd_mul (three_dvd_two_pow_add_one hoddm) hd
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      root := hcase
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)

theorem mem_powerRange {N U w i p : ℕ} (hw : 0 < w) (hi : 0 < i)
    (hN : N ≤ p) (hU : p < U) (he : 2 ^ i * w = p + 1) : p ∈ powerRange N U w := by
  have hu : 2 ^ i ≤ U / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hpow : 0 < 2 ^ i := by positivity
  have hiU := (Nat.le_log2 (show U / w ≠ 0 by omega)).mpr hu
  have hn : N / w < 2 ^ i := by
    by_contra! h'
    have hmul := (Nat.le_div_iff_mul_le hw).mp h'
    omega
  have hil : (N / w).log2 < i := by
    by_cases hzero : N / w = 0
    · simpa [hzero] using hi
    · exact (Nat.log2_lt hzero).mpr hn
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩

def seedResidues (p : ℕ) : Bool := p % 3 == 2 && p % 1024 == 1

def allowedPowers (free : Bool) (N U w : ℕ) : List ℕ :=
  if free then powerRange N U w else
    let p := 2 * w - 1
    if decide (N ≤ p ∧ p < U) && seedResidues p then [p] else []

def rangeCandidates (hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 6 != 0)).flatMap fun j =>
    let free := hasSeed || (3 ^ j * S) % 243 != 0
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => allowedPowers free N U (3 ^ j * d)

theorem seed_power_one {i p w : ℕ} (hi : 1 ≤ i) (hmod : p % 1024 = 1)
    (hpow : p+1 = 2^i*w) : i = 1 := by
  by_contra h
  have hi2 : 2 ≤ i := by omega
  have hd : 4 ∣ 2^i := pow_dvd_pow 2 hi2
  have h4 : 4 ∣ p+1 := hpow ▸ hd.mul_right _
  omega

set_option maxHeartbeats 1200000 in
theorem rootCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] N)
    (hpred : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := state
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hpred c hc hc2 hcz hcp
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hwU : 3^j * d ≤ U := by
    have hOne : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul_right (3^j * d) hOne
    simp only [one_mul] at this
    omega
  have dmem := mem_subProdsLe (U / 3^j) (opens X)
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^j)).mpr (by simpa [mul_comm] using hwU))
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_flatMap.mpr
    ⟨d, dmem, ?_⟩⟩
  · exact bne_iff_ne.mpr fun he => hled (Nat.dvd_of_mod_eq_zero he)
  · unfold allowedPowers
    split
    · exact mem_powerRange hw0 hi1 hN hU hpw.symm
    · rename_i hclosed
      have hb : X.any seedResidues = false ∧ (3^j * succProd X) % 243 = 0 := by
        simpa only [Bool.or_eq_true, Bool.not_eq_true, bne_iff_ne, not_or, not_not] using hclosed
      have hdiv := (Nat.dvd_of_mod_eq_zero hb.2).trans (Nat.mul_dvd_mul_right hjdvd (succProd X))
      have hres : seedResidues p = true := by
        by_contra hn
        have state' : St P X [3] N := ⟨hXP,hXn,hY,hcl⟩
        apply reserve_kill C (incl state' hp hpX)
        change ((p+1)*succProd X % 243 == 0 && !(seedResidues p || X.any seedResidues)) = true
        rw [Bool.not_eq_true] at hn
        simp [Nat.mod_eq_zero_of_dvd hdiv, hb.1, hn]
      have hshape : p % 3 = 2 ∧ p % 1024 = 1 := by
        simpa only [seedResidues, Bool.and_eq_true, beq_iff_eq] using hres
      have hmod := hshape.2
      have hione : i = 1 := seed_power_one hi1 hmod hpw
      have val : 2 * (3^j * d) - 1 = p := by
        rw [hione, pow_one] at hpw
        rw [← hpw, Nat.add_sub_cancel]
      simp [val, hN, hU, hres]

theorem leastCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] p) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  apply rootCandidate C ⟨state.1,state.2.1,state.2.2.1,fun q hq h => state.2.2.2 q hq (by omega)⟩ _ hp hpX hN hU
  intro c hc hc2 hc3 hd
  have hcP := C.s1 c hc hc2 hc3 p hp hd
  have h2c := two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 hd
  exact state.2.2.2 c hcP (by have := hc.two_le; omega)

def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p

theorem skip_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X known : List ℕ} {N p : ℕ}
    (state : St P X [3] N) (hp : p ∈ P) (hpX : p ∉ X) (hk : ∀ q ∈ known, q ∈ X) :
    fastSkip known (succProd X) X.prod p = false := by
  have state' := incl state hp hpX
  have h3 : p ≠ 3 := fun he => state.2.2.1 3 (by simp) (he ▸ hp)
  have hm : memB p known = false := by
    by_contra hc
    exact hpX (hk p ((memB_iff p known).mp (by simpa only [Bool.not_eq_false] using hc)))
  have hu : upOkA (p*X.prod) ((p+1)*succProd X) = false := by
    by_contra hc
    apply up_kill C state'
    change upOkA (p*X.prod) ((p+1)*succProd X) = true
    simpa only [Bool.not_eq_false] using hc
  simp [fastSkip, h3, hm, hu, not_comp (C.hP p hp).1 (C.hP p hp).2]

def fromPrefix (X : List ℕ) (p : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X

theorem preferred_child (X : List ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p+1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ ({3} : Finset ℕ)) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ)) ∧
    (g p = 1 ∨ g p ∈ X → fromPrefix X p) := by
  classical
  obtain ⟨a,ha⟩ := exists_child (insert 3 X.toFinset)
  obtain ⟨b,hb⟩ := exists_child ({3} : Finset ℕ)
  refine ⟨fun p => if a p = 1 then b p else a p, fun p => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨(hb p).1, (hb p).2.1, (hb p).2.2.1, fun _ c hc h2 h3 hd =>
      List.mem_toFinset.mp ((Finset.mem_insert.mp ((ha p).2.1 h c hc h2 hd)).resolve_left h3)⟩
  · have ha' := (ha p).2.2.1 h
    have h3 : a p ≠ 3 := fun e => ha'.2.2 (e ▸ Finset.mem_insert_self _ _)
    have hX : a p ∉ X := fun he => ha'.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr he))
    exact ⟨(ha p).1, fun h' => (h h').elim,
      fun _ => ⟨ha'.1, ha'.2.1, fun h' => h3 (Finset.mem_singleton.mp h')⟩,
      fun he => (he.elim h hX).elim⟩

def pathWeight (q : ℕ) : ℚ := ((q : ℚ)+1) / ((q : ℚ)-1)

theorem pathWeight_one {q : ℕ} (h : 2 ≤ q) : 1 ≤ pathWeight q := by
  have h' : (2 : ℚ) ≤ q := by exact_mod_cast h
  unfold pathWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ opens X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ opens X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ (opens X).toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
    (((w2 : ℚ)+1) / ((w2 : ℚ)-3)) := by
  classical
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ pathWeight q := fun q hq => B_nonneg (C.hP q (hRP q hq)).1.pos
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ (opens X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, pathWeight q ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1)
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((w2 : ℚ) + 1) / ((w2 : ℚ) - 3) := by
    refine tail_bound _ _ w2 rfl (by omega)
      (fun q hq => by
        have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq))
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
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hprodB : ∏ q ∈ B, pathWeight q ≤ pathWeight w3 ^ ledgerLeft X := by
    calc
      _ ≤ ∏ _q ∈ B, pathWeight w3 := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨ha',h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hR,hgq⟩ := Finset.mem_filter.mp ha'
        exact B_anti hw3 (hb q (hRP q hR) (hQX q (hRQ q hR))
          (fun c hc hc2 hdiv => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3)
      _ = pathWeight w3 ^ B.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (pathWeight_one hw3) hcardB
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ pathWeight w3 ^ ledgerLeft X := pow_nonneg (zero_le_one.trans (pathWeight_one hw3)) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

theorem first_le_bound (V : ℕ) (f : ℕ → Bool) : ∀ ps, firstAt V f ps ≤ V := by
  intro ps
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem first_le_member {V p : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hp : p ∈ ps) (hf : f p = true) :
    firstAt V f ps ≤ p := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [firstAt,hf]
    · simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans (ih h) | exact ih h

theorem first_ge {V n : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hn : n ≤ V) (h : ∀ p ∈ ps, n ≤ p) :
    n ≤ firstAt V f ps := by
  induction ps with
  | nil => exact hn
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [firstAt]; split <;> first | exact le_min hp hps | exact hps

def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)

def possibleRoots (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p

theorem root_mem {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p) (hlt : p < V) :
    p ∈ possibleRoots X L V := by
  have hL : L ≤ p := by by_contra! hh; exact hx (state.2.2.2 p hp hh)
  refine List.mem_filter.mpr ⟨rootCandidate C state hsrc hp hx hL hlt, ?_⟩
  simp [hL, skip_false C state hp hx (fun q hq => (List.mem_filter.mp hq).1)]

def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs

def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs

def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs

theorem closed_filter {P : Finset ℕ} {m L p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (only3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c = 3) :
    noOpen (opens X) p = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have hx := (List.mem_filter.mp hc).1
  have hcp := C.hP c (state.1 c hx)
  apply bne_iff_ne.mpr
  intro hz
  exact state.2.2.1 3 (by simp) ((only3 c hcp.1 hcp.2 (Nat.dvd_of_mod_eq_zero hz)) ▸ state.1 c hx)

theorem first_bound_of_root {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p)
    {f : ℕ → Bool} (hf : f p = true) : firstAt V f (possibleRoots X L V) ≤ p := by
  by_cases h : p < V
  · exact first_le_member (root_mem C state hp hx hsrc h) hf
  · exact (first_le_bound ..).trans (by omega)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := possibleRoots X L V
    let O := opens X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
      (((w2 : ℚ)+1)/((w2 : ℚ)-3)) := by
  dsimp only
  have hps : ∀ p ∈ possibleRoots X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f (possibleRoots X L V) := fun f => first_ge (hL.trans hV) hps
  apply root_weight_envelope C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact first_bound_of_root C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply first_bound_of_root C state hq hx hsrc
    simp [closed_filter C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply first_bound_of_root C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [closed_filter C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod

theorem path_product : ∀ W : List ℕ, (∀ w ∈ W, 2 ≤ w) →
    (W.map pathWeight).prod = (succProd W : ℚ) / (precProd W : ℚ)
  | [], _ => by simp [succProd,precProd]
  | w :: ws, h => by
    have hw := h w List.mem_cons_self
    have hh := path_product ws (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc : ((w-1 : ℕ) : ℚ) = (w : ℚ)-1 := Nat.cast_sub (by omega)
    simp only [List.map_cons, List.prod_cons, hh]
    simp only [succProd, precProd, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add_one, hc, pathWeight]
    exact div_mul_div_comm ..

def classWeights (xs O : List ℕ) (V E : ℕ) : List ℕ :=
  O.map (anchorCut xs V) ++ List.replicate E (threeCut xs O V)

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*244*succProd X*succProd W*(t+1))
    (2*2^256*243*X.prod*precProd W*(t-3))

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (h : sharpOk X L V = true) : False := by
  classical
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*244*succProd X*succProd W*(t+1))
    (2*2^256*243*X.prod*precProd W*(t-3))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : 2 ≤ 5).trans (hcut _)
    · have he := List.eq_of_mem_replicate h
      subst w
      exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWD : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      pathWeight (threeCut xs O V) ^ ledgerLeft X = (succProd W : ℚ)/(precProd W : ℚ) := by
    rw [← path_product W hW]
    have hO : O.Nodup := state.2.1.filter _
    rw [List.prod_toFinset _ hO]
    simp [W, classWeights, List.map_append, List.map_map, Function.comp_def]
  have hmass := cut_mass C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * pathWeight (threeCut xs O V) ^ ledgerLeft X *
    (((t : ℚ)+1)/((t : ℚ)-3)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := balance_q C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(244/243)*(succProd X/X.prod)*
    ((succProd W : ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < precProd W := by exact_mod_cast hWD
    have hT : (0:ℚ) < (t:ℚ)-3 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 3 ≤ t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    exact hh
  have hright : (1+1/(2:ℚ)^m)*(244/243)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(244/243)*((succProd X:ℚ)/X.prod)*((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(244/243)*((succProd X:ℚ)/X.prod *
          (((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := opens X
    let S := succProd X
    let Z := X.prod
    sharpOk X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => sharpCheck holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, sharpCheck holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact sharp_kill C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := leastCandidate C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [skip_false C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill C (X := X) (L := U) _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩
end FiveHigh

namespace FiveFixed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

abbrev comp := FiveArith.comp

def opens {anchor : ℕ} (X : List ℕ) : List ℕ :=
  X.filter (fun c => (c != 61 && c != anchor) && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

structure Ctx {anchor : ℕ} (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  hseed : ∀ p ∈ P, ¬ anchor ∣ p+1
  hm : 256 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem no_factor {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := no_factor hp _

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {anchor : ℕ} {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61) (hf : c ≠ anchor)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ (opens (anchor := anchor)) X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h61, hf⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem up_kill {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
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
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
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

def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)

theorem mem_powerRange {N U w i p : ℕ} (hw : 0 < w) (hi : 0 < i)
    (hN : N ≤ p) (hU : p < U) (he : 2 ^ i * w = p + 1) : p ∈ powerRange N U w := by
  have hu : 2 ^ i ≤ U / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hpow : 0 < 2 ^ i := by positivity
  have hiU := (Nat.le_log2 (show U / w ≠ 0 by omega)).mpr hu
  have hn : N / w < 2 ^ i := by
    by_contra! h'
    have hmul := (Nat.le_div_iff_mul_le hw).mp h'
    omega
  have hil : (N / w).log2 < i := by
    by_cases hzero : N / w = 0
    · simpa [hzero] using hi
    · exact (Nat.log2_lt hzero).mpr hn
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩

def seedResidues (_p : ℕ) : Bool := false

def rangeCandidates (_hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 6 != 0)).flatMap fun j =>
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => powerRange N U (3 ^ j * d)

set_option maxHeartbeats 1200000 in
theorem rootCandidate {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] N)
    (hpred : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) ((opens (anchor := anchor)) X) (succProd X) N U := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := state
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ (opens (anchor := anchor)) X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hpred c hc hc2 hcz hcp
    refine (mem_opens (anchor := anchor)) hcX (fun e => C.hc61 p hp (e ▸ hcp)) (fun e => C.hseed p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ ((opens (anchor := anchor)) X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hwU : 3^j * d ≤ U := by
    have hOne : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul_right (3^j * d) hOne
    simp only [one_mul] at this
    omega
  have dmem := mem_subProdsLe (U / 3^j) ((opens (anchor := anchor)) X)
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^j)).mpr (by simpa [mul_comm] using hwU))
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_flatMap.mpr
    ⟨d, dmem, ?_⟩⟩
  · exact bne_iff_ne.mpr fun he => hled (Nat.dvd_of_mod_eq_zero he)
  · exact mem_powerRange hw0 hi1 hN hU hpw.symm

theorem leastCandidate {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] p) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) ((opens (anchor := anchor)) X) (succProd X) N U := by
  apply (rootCandidate (anchor := anchor)) C ⟨state.1,state.2.1,state.2.2.1,fun q hq h => state.2.2.2 q hq (by omega)⟩ _ hp hpX hN hU
  intro c hc hc2 hc3 hd
  have hcP := C.s1 c hc hc2 hc3 p hp hd
  have h2c := two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 hd
  exact state.2.2.2 c hcP (by have := hc.two_le; omega)

def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p

theorem skip_false {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m) {X known : List ℕ} {N p : ℕ}
    (state : St P X [3] N) (hp : p ∈ P) (hpX : p ∉ X) (hk : ∀ q ∈ known, q ∈ X) :
    fastSkip known (succProd X) X.prod p = false := by
  have state' := incl state hp hpX
  have h3 : p ≠ 3 := fun he => state.2.2.1 3 (by simp) (he ▸ hp)
  have hm : memB p known = false := by
    by_contra hc
    exact hpX (hk p ((memB_iff p known).mp (by simpa only [Bool.not_eq_false] using hc)))
  have hu : upOkA (p*X.prod) ((p+1)*succProd X) = false := by
    by_contra hc
    apply (up_kill (anchor := anchor)) C state'
    change upOkA (p*X.prod) ((p+1)*succProd X) = true
    simpa only [Bool.not_eq_false] using hc
  simp [fastSkip, h3, hm, hu, not_comp (C.hP p hp).1 (C.hP p hp).2]

def fromPrefix (X : List ℕ) (p : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X

theorem preferred_child (X : List ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p+1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ ({3} : Finset ℕ)) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ)) ∧
    (g p = 1 ∨ g p ∈ X → fromPrefix X p) := by
  classical
  obtain ⟨a,ha⟩ := exists_child (insert 3 X.toFinset)
  obtain ⟨b,hb⟩ := exists_child ({3} : Finset ℕ)
  refine ⟨fun p => if a p = 1 then b p else a p, fun p => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨(hb p).1, (hb p).2.1, (hb p).2.2.1, fun _ c hc h2 h3 hd =>
      List.mem_toFinset.mp ((Finset.mem_insert.mp ((ha p).2.1 h c hc h2 hd)).resolve_left h3)⟩
  · have ha' := (ha p).2.2.1 h
    have h3 : a p ≠ 3 := fun e => ha'.2.2 (e ▸ Finset.mem_insert_self _ _)
    have hX : a p ∉ X := fun he => ha'.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr he))
    exact ⟨(ha p).1, fun h' => (h h').elim,
      fun _ => ⟨ha'.1, ha'.2.1, fun h' => h3 (Finset.mem_singleton.mp h')⟩,
      fun he => (he.elim h hX).elim⟩

def pathWeight (q : ℕ) : ℚ := ((q : ℚ)+1) / ((q : ℚ)-1)

theorem pathWeight_one {q : ℕ} (h : 2 ≤ q) : 1 ≤ pathWeight q := by
  have h' : (2 : ℚ) ≤ q := by exact_mod_cast h
  unfold pathWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {anchor : ℕ} {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : (Ctx (anchor := anchor)) P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ (opens (anchor := anchor)) X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ (opens (anchor := anchor)) X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
    (((w2 : ℚ)+1) / ((w2 : ℚ)-3)) := by
  classical
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (opens (anchor := anchor)) X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine (mem_opens (anchor := anchor)) hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1)) (fun e => C.hseed q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ pathWeight q := fun q hq => B_nonneg (C.hP q (hRP q hq)).1.pos
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ ((opens (anchor := anchor)) X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, pathWeight q ≤ ∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1)
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((w2 : ℚ) + 1) / ((w2 : ℚ) - 3) := by
    refine tail_bound _ _ w2 rfl (by omega)
      (fun q hq => by
        have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq))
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
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hprodB : ∏ q ∈ B, pathWeight q ≤ pathWeight w3 ^ ledgerLeft X := by
    calc
      _ ≤ ∏ _q ∈ B, pathWeight w3 := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨ha',h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hR,hgq⟩ := Finset.mem_filter.mp ha'
        exact B_anti hw3 (hb q (hRP q hR) (hQX q (hRQ q hR))
          (fun c hc hc2 hdiv => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3)
      _ = pathWeight w3 ^ B.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (pathWeight_one hw3) hcardB
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens (anchor := anchor)) X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ pathWeight w3 ^ ledgerLeft X := pow_nonneg (zero_le_one.trans (pathWeight_one hw3)) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

theorem first_le_bound (V : ℕ) (f : ℕ → Bool) : ∀ ps, firstAt V f ps ≤ V := by
  intro ps
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem first_le_member {V p : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hp : p ∈ ps) (hf : f p = true) :
    firstAt V f ps ≤ p := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [firstAt,hf]
    · simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans (ih h) | exact ih h

theorem first_ge {V n : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hn : n ≤ V) (h : ∀ p ∈ ps, n ≤ p) :
    n ≤ firstAt V f ps := by
  induction ps with
  | nil => exact hn
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [firstAt]; split <;> first | exact le_min hp hps | exact hps

def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)

def possibleRoots {anchor : ℕ} (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) ((opens (anchor := anchor)) X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p

theorem root_mem {anchor : ℕ} {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p) (hlt : p < V) :
    p ∈ (possibleRoots (anchor := anchor)) X L V := by
  have hL : L ≤ p := by by_contra! hh; exact hx (state.2.2.2 p hp hh)
  refine List.mem_filter.mpr ⟨(rootCandidate (anchor := anchor)) C state hsrc hp hx hL hlt, ?_⟩
  simp [hL, (skip_false (anchor := anchor)) C state hp hx (fun q hq => (List.mem_filter.mp hq).1)]

def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs

def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs

def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs

theorem closed_filter {anchor : ℕ} {P : Finset ℕ} {m L p : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (only3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c = 3) :
    noOpen ((opens (anchor := anchor)) X) p = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have hx := (List.mem_filter.mp hc).1
  have hcp := C.hP c (state.1 c hx)
  apply bne_iff_ne.mpr
  intro hz
  exact state.2.2.1 3 (by simp) ((only3 c hcp.1 hcp.2 (Nat.dvd_of_mod_eq_zero hz)) ▸ state.1 c hx)

theorem first_bound_of_root {anchor : ℕ} {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p)
    {f : ℕ → Bool} (hf : f p = true) : firstAt V f ((possibleRoots (anchor := anchor)) X L V) ≤ p := by
  by_cases h : p < V
  · exact first_le_member ((root_mem (anchor := anchor)) C state hp hx hsrc h) hf
  · exact (first_le_bound ..).trans (by omega)

theorem cut_mass {anchor : ℕ} {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := (possibleRoots (anchor := anchor)) X L V
    let O := (opens (anchor := anchor)) X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
      (((w2 : ℚ)+1)/((w2 : ℚ)-3)) := by
  dsimp only
  have hps : ∀ p ∈ (possibleRoots (anchor := anchor)) X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f ((possibleRoots (anchor := anchor)) X L V) := fun f => first_ge (hL.trans hV) hps
  apply (root_weight_envelope (anchor := anchor)) C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact (first_bound_of_root (anchor := anchor)) C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply (first_bound_of_root (anchor := anchor)) C state hq hx hsrc
    simp [(closed_filter (anchor := anchor)) C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply (first_bound_of_root (anchor := anchor)) C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [(closed_filter (anchor := anchor)) C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod

theorem path_product : ∀ W : List ℕ, (∀ w ∈ W, 2 ≤ w) →
    (W.map pathWeight).prod = (succProd W : ℚ) / (precProd W : ℚ)
  | [], _ => by simp [succProd,precProd]
  | w :: ws, h => by
    have hw := h w List.mem_cons_self
    have hh := path_product ws (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc : ((w-1 : ℕ) : ℚ) = (w : ℚ)-1 := Nat.cast_sub (by omega)
    simp only [List.map_cons, List.prod_cons, hh]
    simp only [succProd, precProd, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add_one, hc, pathWeight]
    exact div_mul_div_comm ..

def classWeights (xs O : List ℕ) (V E : ℕ) : List ℕ :=
  O.map (anchorCut xs V) ++ List.replicate E (threeCut xs O V)

def sharpOk {anchor : ℕ} (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots (anchor := anchor)) X L V
  let O := (opens (anchor := anchor)) X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*244*succProd X*succProd W*(t+1))
    (2*2^256*243*X.prod*precProd W*(t-3))

theorem sharp_kill {anchor : ℕ} {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : (Ctx (anchor := anchor)) P m)
    (state : St P X [3] L) (h : (sharpOk (anchor := anchor)) X L V = true) : False := by
  classical
  let xs := (possibleRoots (anchor := anchor)) X L V
  let O := (opens (anchor := anchor)) X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*244*succProd X*succProd W*(t+1))
    (2*2^256*243*X.prod*precProd W*(t-3))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : 2 ≤ 5).trans (hcut _)
    · have he := List.eq_of_mem_replicate h
      subst w
      exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWD : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      pathWeight (threeCut xs O V) ^ ledgerLeft X = (succProd W : ℚ)/(precProd W : ℚ) := by
    rw [← path_product W hW]
    have hO : O.Nodup := state.2.1.filter _
    rw [List.prod_toFinset _ hO]
    simp [W, classWeights, List.map_append, List.map_map, Function.comp_def]
  have hmass := (cut_mass (anchor := anchor)) C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * pathWeight (threeCut xs O V) ^ ledgerLeft X *
    (((t : ℚ)+1)/((t : ℚ)-3)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := (balance_q (anchor := anchor)) C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(244/243)*(succProd X/X.prod)*
    ((succProd W : ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < precProd W := by exact_mod_cast hWD
    have hT : (0:ℚ) < (t:ℚ)-3 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 3 ≤ t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    exact hh
  have hright : (1+1/(2:ℚ)^m)*(244/243)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(244/243)*((succProd X:ℚ)/X.prod)*((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(244/243)*((succProd X:ℚ)/X.prod *
          (((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))

def sharpCheck {anchor : ℕ} (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens (anchor := anchor)) X
    let S := succProd X
    let Z := X.prod
    (sharpOk (anchor := anchor)) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck (anchor := anchor)) holes f (b.1 :: X) (b.1 + 1) b.2)))

theorem sharpSound {anchor : ℕ} {m : ℕ} {P : Finset ℕ} (C : (Ctx (anchor := anchor)) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck (anchor := anchor)) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill (anchor := anchor)) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate (anchor := anchor)) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false (anchor := anchor)) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill (anchor := anchor) (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩
end FiveFixed

namespace FiveFixed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
set_option maxHeartbeats 1500000 in
theorem initial1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*2) = 2) :
    ∃ P, Ctx (anchor := 5) P (padicValNat 2 n) ∧ St P [5, 31, 61] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1+3^5 := by decide
  have h61 := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31 := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61 (by decide)
  have hseedDiv : 5 ∣ 2^m+1 :=
    (by decide : 5 ∣ 2^2+1).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hbig)
  have h5 := S2 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 5) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      hseed := S4 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 1500000 in
theorem initial2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*4) = 4) :
    ∃ P, Ctx (anchor := 17) P (padicValNat 2 n) ∧ St P [17, 31, 61] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1+3^5 := by decide
  have h61 := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31 := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61 (by decide)
  have hseedDiv : 17 ∣ 2^m+1 :=
    (by decide : 17 ∣ 2^4+1).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hbig)
  have h17 := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 17) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      hseed := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 1500000 in
theorem initial3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*8) = 8) :
    ∃ P, Ctx (anchor := 257) P (padicValNat 2 n) ∧ St P [11, 43, 257, 31, 61] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1+3^5 := by decide
  have h61 := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31 := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61 (by decide)
  have hseedDiv : 257 ∣ 2^m+1 :=
    (by decide : 257 ∣ 2^8+1).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hbig)
  have h257 := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have h43 := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257 (by decide)
  have h11 := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43 (by decide)
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 257) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      hseed := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end FiveFixed

/- Exact successor closures for the small dyadic exponents. -/
namespace FiveClosure
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_mul_le)

theorem value_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3^5) * ∏ p ∈ P, (p+1) =
        2^(padicValNat 2 n+1)*3^5*∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  exact ⟨_, hP, (fun h3 => (Finset.mem_filter.mp h3).2 (Finset.mem_singleton_self 3)), E⟩

theorem closed_kill {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (L : Finset ℕ) (k : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
    (closed : (2^m+1)*(1+3^5)*∏ p ∈ L, (p+1) ∣ (6*∏ p ∈ L, p)^k)
    (bad : ∀ T ∈ L.powerset,
      (2^m+1)*(1+3^5)*∏ p ∈ T, (p+1) ≠ 2^(m+1)*3^5*∏ p ∈ T, p) : False := by
  classical
  apply bad P _ E
  apply Finset.mem_powerset.mpr
  by_contra! h
  obtain ⟨v,hv,hvL⟩ := Finset.not_subset.mp h
  have nonempty : (P \ L).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hv,hvL⟩⟩
  let q := (P \ L).max' nonempty
  have hq := Finset.mem_sdiff.mp (Finset.max'_mem (P \ L) nonempty)
  have hpq := (hP q hq.1).1
  have hn2 := (hP q hq.1).2
  have hn3 : q ≠ 3 := fun h => h3 (h ▸ hq.1)
  have outside : ¬ q ∣ (2^m+1)*(1+3^5)*∏ p ∈ L, (p+1) := by
    intro hd
    have hprod := hpq.dvd_of_dvd_pow (hd.trans closed)
    rcases hpq.dvd_mul.mp hprod with hs | hs
    · have h23 : q ∣ 2*3 := hs
      rcases hpq.dvd_mul.mp h23 with h2 | h3'
      · exact hn2 ((Nat.prime_dvd_prime_iff_eq hpq Nat.prime_two).mp h2)
      · exact hn3 ((Nat.prime_dvd_prime_iff_eq hpq Nat.prime_three).mp h3')
    · obtain ⟨p,hp,hqp⟩ := (hpq.prime.dvd_finsetProd_iff _).mp hs
      have eq : q = p := (Nat.prime_dvd_prime_iff_eq hpq (hL p hp)).mp hqp
      have mem : q ∈ L := eq ▸ hp
      exact hq.2 mem
  have qprod : q ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem _ hq.1
  have left := qprod.mul_left (2^(m+1)*3^5)
  rw [← E] at left
  rcases hpq.dvd_mul.mp left with seed | tail
  · exact outside (seed.mul_right _)
  · obtain ⟨p,hp,hqp⟩ := (hpq.prime.dvd_finsetProd_iff _).mp tail
    by_cases hpL : p ∈ L
    · exact outside ((hqp.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hpL)).mul_left _)
    · have hle : p ≤ q := Finset.le_max' _ p (Finset.mem_sdiff.mpr ⟨hp,hpL⟩)
      have htw := two_mul_le hpq hn2 (hP p hp).1 (hP p hp).2 hqp
      have := hpq.two_le
      omega
end FiveClosure

/- The exact unitary balance fails for every dyadic exponent at most 255.
The merged exponent sieve covers 10 through 255 except 11 and 13.
The small residual closures are checked separately. -/
namespace FiveClosure

theorem small_balance_excluded {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hm : m < 256) : False := by
  by_cases hcases : m ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply closed_kill hP h3 E ({31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({17,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({11,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,7,13,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({11,31,43,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({11,31,43,61,257} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,19,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,19,31,61,683} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,19,31,61,683,2731} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hcases
    have except : m ∉ ({11, 13} : Finset ℕ) := by simpa using (show m ≠ 11 ∧ m ≠ 13 by omega)
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E
      m (by omega) (by omega) except
    exact Nat.mod_eq_of_lt (by omega)

theorem small_excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hm : padicValNat 2 n < 256) : False := by
  obtain ⟨P,hP,h3,E⟩ := value_balance hn hc he
  exact small_balance_excluded hP h3 E hm

end FiveClosure

/- Partition of the dyadic exponents using the merged Fermat factor sieve. -/
namespace FiveClosure

set_option maxHeartbeats 3500000 in
theorem partition {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    m%2 = 1 ∨ m%4 = 2 ∨ m%8 = 4 ∨ m%16 = 8 ∨ 512 ∣ m := by
  by_cases h1 : m%2 = 1
  · exact Or.inl h1
  apply Or.inr
  by_cases h2 : m%4 = 2
  · exact Or.inl h2
  apply Or.inr
  by_cases h3' : m%8 = 4
  · exact Or.inl h3'
  apply Or.inr
  by_cases h4 : m%16 = 8
  · exact Or.inl h4
  apply Or.inr
  have h16 : 16 ∣ m := by omega
  have w4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 16 (by decide) (by decide) (by decide)
  have h32 : 32 ∣ m := by clear * - h16 w4; omega
  have w5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 32 (by decide) (by decide) (by decide)
  have h64 : 64 ∣ m := by clear * - h32 w5; omega
  have w6 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 64 (by decide) (by decide) (by decide)
  have h128 : 128 ∣ m := by clear * - h64 w6; omega
  have w7 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 128 (by decide) (by decide) (by decide)
  have h256 : 256 ∣ m := by clear * - h128 w7; omega
  have w8 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 256 (by decide) (by decide) (by decide)
  have h512 : 512 ∣ m := by clear * - h256 w8; omega
  exact h512
end FiveClosure

namespace FiveHigh
def readVar : ℕ → ℕ → ℕ × ℕ
  | 0, buf => (0,buf)
  | fuel+1, buf =>
    let byte := buf % 256
    let rest := buf / 256
    if byte < 128 then (byte,rest) else
      let next := readVar fuel rest
      (byte-128+128*next.1,next.2)

def decodeCert : ℕ → ℕ → ℕ → SharpCert × ℕ
  | 0, _, buf => (.cut,buf)
  | fuel+1, N, buf =>
    let tag := readVar 24 buf
    if tag.1 = 0 then (.cut,tag.2) else
      let dist := readVar 24 tag.2
      let L := N + dist.1
      let count := (tag.1-1)/2
      let window := if tag.1 % 2 = 1 then 16*L else 0
      let init : List (ℕ × SharpCert) × ℕ × ℕ := ([],N-1,dist.2)
      let result := (List.range count).foldl (fun st _ =>
        let delta := readVar 24 st.2.2
        let p := st.2.1+delta.1+1
        let child := decodeCert fuel (p+1) delta.2
        ((p,child.1)::st.1,p,child.2)) init
      (.node L window result.1.reverse,result.2.2)

namespace Case0
def packed0 : SharpCert := (decodeCert 64 542 0x107dd07de03389f38a00314ff0001389f000102b7c9000139fd000106ca8106ca820339fd39fe0303e2ff049cfe0565b7000104c8b704c8b80302b7c906e3c50507dd000103a4f7069f940139fd39fe033e87000139fd00014100014142030fffdd1080a00507c5e107c5e20339fd39fe033e8778860503a4f703e3800502acc100014142030fffdd0fffde037bf77bf8030783e7000110809f00014100011ffffd1ffffe034142030fffdd1080a0057bf700017d7e031ffeff1fff800310809f6195f3010ec09f0ec0a00301dfffdf01dfffe0034100010ec09f0ec0a00301e080a101e080a2030fffdd1080a0057bf710fc98050783e71880800703e2ff01889101479fe1479fe2037d1badde0107a1e130aff2013ffefd47a0e0051ffeff1ffffe051be2ff23f79d033c850001018ec281018ec282033ffefd3ffefe031ffeff09aad2ec011c9f853c9e860501f0bb0d93aa09789d06c9d807389f02f7c80714ff4da00509970001389f58c501019189000102bff5000103af8100010e969900010e96990e969a031ffffd2e96980509a4e5000101d0bfff01d0c0800309a4e509a4e60307d7996adeee010e84811f80820707dd000102abb49f02abb4a0033f86df3f86e003389f07c0800b14ff000122f79522f7960302f79700010e969900010e96990e969a031d88e5000108a7e9000108a7e908a7ea0305eeaf000108a7e9268c8d0108a7e908a7ea0305eeaf0e969a051d88e52b9f800702f7972e9698070792c900011ffffd1ffffe030792c90792ca0309e9b558f1d90110fbff10fc80030ed8ff22cc9809099756b80703df000103adf7000103adf703adf80303e2ff00014142030fffdd0fffde0307c5e107c5e20339fd00014100014142030fffdd1080a00507c5e1000110e2e910e2ea037d7e031ffeff1fff800310809f229d810110e2e905df838a015eba915eba920350e2e50182b3c80310e2e910e2ea031ffffd30e2e8054103efae0130e2e701d3bfc70101dfffdf01dfffe0034130e3aa050fffdd1d859c0507c5e117c6820539fd07ffe00503e2ff049cfe0503dcff0aedf80721f721f8030599000101f0df000103e2ff03e3800365b7000129f9000139fd39fe0303e2ff03e3800365b7000104c8b704c8b80329f9018fb20501c6e502d6980701adf9039eda0514cf3be20b).1
set_option maxHeartbeats 0 in
theorem good0 : sharpCheck [] 64 [541, 271, 43, 37, 19, 17, 13, 11, 7, 5, 31, 61] 542 packed0 = true := by decide +kernel

def packed1 : SharpCert := (decodeCert 64 33554168 0x107e3eff9df0001018fed96ff000101aca0c0fd000107e3eff9df028ebc9ddc01018fed96ff0a9ffdd1de072fff000101aca0c0fd000107e3eff9df418097c401018fed96ff00013aadb4a53aadb4a60301aca0c0fd000107e3eff9df000109cabdef8309cabdef8403018fed96ff0a9ffdd1de072fff0a9ffe81de09549098ff15de9bfe0106d7deedfd06d7deedfe032fff000106d7deedfd0001029bfea2e10001029bfea2e1029bfea2e20306d7deedfd08f3dd90e0052fff06d7df9dfe05549098ff5490c9800503abeff99f000107e3eff9df000109cabdef8309cabdef8403018fed96ff000101e6cdf5a3000107e3eff9df000109cabdef8309cabdef8403018fed96ff0adaab8684072fff000101e6cdf5a3000107e3eff9df000109cabdef8309cabdef8403018fed96ff000101e6cdf5a3000107e3eff9df49ecc3c6da013ac092e8ff3ac092e98003018fed96ff0adaab8684072fff0adaabb68409549098ff0001029bfea2e10001029bfea2e1029bfea2e20306d7deedfd7eac93c001029bfea2e11fbdd598cf0106d7deedfd08f3dd90e0052fff0001029bfea2e11aad9295980106d7df9dfd08f3ddc0e005549098ff09c7edd9e00903abeff99f0cf3ddd3800b4cd4dfc70001018fed96ff0001099090badd028ebc9de101018fed96ff0a9ffdd1de052fff0001099090badd418097c801018fed96ff00010183b2dade950183b2dade96030a9ffdd1dd0a9ffdd1de032fff0a9ffe81de07048080929f0a80f1a0ab014cd4dfc705dcc2b8e80953aade97000101aca0c0fd000101aca0c0fd01aca0c0fe0307e3eff9df0001018fed96ff3795dbad0101aca0c0fd12bfa6a4fc0101aca0c0fd01aca0c0fe0307e3eff9df00013ac092e8ff3ac092e98003018fed96ff0a9ffdd1de072fff000101aca0c0fd0eb1d393d90101aca0c0fd01aca0c0fe0307e3eff9df00013ac092e8ff3ac092e98003018fed96ff000108ccaffffeed08ccaffffeee033bcfffffff3e97bed5c6032fff0a9ffe81de09549098ff0001029bfea2e10191d58ee1ea01029bfea2e10da6a9fae90306d7deedfd01b4def7cbbc012fff019d94bfd5c601549098ff09c7edd9e00903abeff99f01e2b7c6c2fe013fd080c29f3fd080c2a003019fffbddf0fbffdd1de0f3c808dd7000101e6cdf5a3000108f3dd90df2a9d94ffeb0101e6cdf5a3000102cf8bf5a99f02cf8bf5a9a00308f3dd90df169f8f8bbf0505dc808dd710b6ab93dc07398484c718f083f7ce010f88e1a2ff0f92a6b5f30301dafbefe710e3dd92e815).1
set_option maxHeartbeats 0 in
theorem good1 : sharpCheck [] 64 [33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] 33554168 packed1 = true := by decide +kernel

def packed2 : SharpCert := (decodeCert 64 4431872 0x119adfff3000123d083df3cfe83d40506f3fbff00012fff00012fff30800305fffff087068080a0880501bcafe09701e7d3eeb40323d083df23d083e00306f3fbff0f97b6ed03038c8183000117d081e9000101a7abedff029cc4f0d10101eafbeddd01eafbedde0301a7abedff029f8eecb20317d081e901befbefea050c8081f500011583f297000101d5f7fbc501d5f7fbc6031583f2971583f2980301a7abedff0001018fed96ff2bed888a01018fed96ff018fed9780035490c8ff27b7a48e970106d7deedfd06d7deedfe035490c8ff03b9dce2d70306e89fb79f08cc9d97a00723d083df01dfffe3f80709fffd832dd080e40703dffefb000119adfff3000123d083df0001059fffcfff00012fff00012fff308003059fffcfff05a0808080056080a08700012fff000139fffbff39fffc80032fff308003059fffcfff09dbdec89b0139fffbff0e92affbf3012fff0c90dcb6d801059fffcfff05d9fffc80076080a087068080a0880701dfffe3f707dfffd480070ddffbff4addffd4074681af44f8aa8e0123d083df000139fffbff000155ed9aff55ed9b800339fffbff39fffc80032fff000155ed9aff55ed9b800339fffbff000155ed9aff000155ed9aff55ed9b800339fffbff018fed9780052fff3a80ac800505dbffddd7000139fffbff39fffc800305dc808dd705dc808dd803248092af000155ed9aff00010b88e59f8d2699c7c80155ed9aff0bded2ba8e0539fffbff00010b88e59f8d0298b1f6dd0155ed9aff078dc9c8ee010bded2ba8d0bded2ba8e0339fffbff0c98d2b68e072fff00010b88e59f8d77bda4cf0155ed9aff0489adbbbd010bded2ba8d0bded2ba8e0339fffbff0cb486f9eb010c98d2b68d0c98d2b68e032fff0c98d2e68e0905fffff087078fedb7880901dfffe3f7089a8080800b0ea5fdaf31f681900503829fe101c5e2b90119adfff3000101b09cf29b000175f7db9f000104aa87f4df04aa87f4e00375f7db9f75f7dba003029cb0809f04c2c4cddc0734f8a0f14ea6a0e6050cc99eed3da885db0d).1
set_option maxHeartbeats 0 in
theorem good2 : sharpCheck [] 64 [4431871, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] 4431872 packed2 = true := by decide +kernel

def packed3 : SharpCert := (decodeCert 64 131072 0x11adeff1adf80030ea5ff00017d7e031ccb811ccb820303b3fd03b3fe030ea5ff0ea6800301da9f00012a87dd2a87de0305a0fd00011adeff1ffffe054100011adeff00012a87dd00012bcb8700012a87dd55d2e60505a0fd000135bdff35be800305a0fd05a0fe031adeff4a87dc07411adfc2050ea5bd000103b3fd148798011ccbff00010ec09f01c3e9e8010ec09f0ec0a00301dccbe101eb8c820503b3fd1ffffe054100010ec09f0ec0a00301dccbe101dccbe20303b3fd0b96f3010ec09f000101f8d2ed000102a082870498d4f60507fffe97000101f8d2ed000102a0828702c185870101f8d2ed000131afffdf31afffe00302a0828705b1f8f60507fffe970c98d38e0705f1bfdf0df1bdf8050ec09f019af0d80301dfffdf01eec080054103b4c0050ea5bd11d9fe0701da9f10c7d90701a7ff00011ffeff1fff800310809f548dc6010ec09f000101c7b7df000101b09cf3000101c7b7df02f7d4d4050ec09f01d5f8800501bfffe101cec082051ffffd41cbb4034126d9b0010fffdd1080a00501a7ff11a8a00501e7df00012a87dd2a87de037d00012a87dd0197f10115f6a100012a87dd3ffe80057d2a88dc051ffeff1ffffe0510809f00014a87db01afe2a8010ec09f0ec0a003379fdf00010ec09f0ec0a003379fdf379fe0035ed8a300010195f8830195f884032a87dd000101b6e3ad000108eabbeb78828e0102a7ffd3000ec09f00011bf7edff16b88b9701038c8183000101d4fbeee301d4fbeee40303dffefb000153aade9711d392bc0153aade9753aade980302cddfffff03a18ade98054681af000105dbffddd700010292a5f3d707eea5d1b00501da80d7000dfffe973383eea00d01bfffe10e97def00b1ffffd01dfffe0094100010ec09f0ec0a003379fdf0c99e001379fdf379fe0035ed8a300010195f8830195f884034a889d01e080a2070fffdd5a87fc07038fdf1390800503dfff00013ffefd3ffefe031ffeff000155d2e5000155d2e5018df4db037d000115d4e5000115d4e559adf6033ffdff00010ec09f0ec0a0036aacfb52ceaa0115d4e5000102c88b8f1caadc010ec09f000102c88b8f000105eadeb1000106debfff0cc99eb2050ec09f02d6cbb0056aacfb018c95930106d2e7df28a8fee10107ad96b70dfffe98056aacfb7c8a890315d4e503d6cd92093ffdff01bfffe2077d55d3e4071ffeff75d2e4070ea5ff00010ec09f04b1d1a7010ec09f0ec0a003018081e103dfb0bd013ffefd01cec180072ea4ff37e6f10301da9f00010ec09f0ec0a0036aacfb2c9fe7010185d38301f0808005038fdf000101d6c59306868fe60151babf000119adfff3000101bcafe09701bcafe0980323d083df3cfe83d4050ea5fdaf01d086fcb2010fcbbecf32c99ddb050ec09f1ad9b4b50101f38fdf04a9cfd40903dfff36ef800b018fff1880800d).1
set_option maxHeartbeats 0 in
theorem good3 : sharpCheck [([33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61],33554168), ([4431871, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61],4431872)] 64 [131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] 131072 packed3 = true := by decide +kernel

def packed4 : SharpCert := (decodeCert 64 8192 0x101da9f00014142030ea5bd00014100014142030ea5bd0ea6800501da9f0fffde0501a7ff00010fffdd0fffde0301a7ff01a8800301e7df00014100014142030fffdd1080a005038fdf038fe00303dfff000103b3fd03b3fe030ea5ff0ea6800301da9f0001411ba5be014142030ea5bd62acd5011ccbff1ccc800303b3fd09d2f00341258e0103b3fd000101cec08101cec082031ffffd1ffffe034103b4c0050ea5bd0ea6800501da9f1080a007038fdf000110809f4b93ff011ffffd1ffffe0341000102ffe99b000102ffe99b02ffe99c0303c9c08b000103c9c08b03c9c08c0302a7ffd30185e4dbb3010fcbbecf3cd7e39d0301eebfff0adfe8fc094142030fffdd1080a005038fdf1390800503dfff0ec9d107018fff0003e2ff000135befd35befe03059fff05a080031adeff0001479fe1000141c09f000141c09f41c0a003479fe10188e082057d000141c09f41c0a00307a1e1000141c09f000141c09f41c0a00307a1e148e282053ffdff000141c09f000141c09f41c0a00307a1e10001059df4b1059df4b20341c09f0001038c8183000103dffefb000103dffefb03dffefc0309b2ffff000109b2ffff09b380800307e5e09f1884e0a00907a1e101b082cf053ffdff0188e082077d47a0e007059fff000111e1e1018686c70111e1e111e1e20335bdff000101d8dadf01d8dae00311e1e1000101d8dadf01f1b2bdd80102def8e09f02def8e0a00311e1e101eabcc20535bdff62a0d4057d000107a1e100012af8879b2af8879c0307a1e10cdbce030abfff000102dfffe9ff000102def8e09f05bef8caa00511e1e12981da0335bdff01d5a6cee60101e8b8bfff01e8b8c080031fe9bfc1831fe9bfc184032ba71ae792afe30115bfd3d515dbdbaa057d47a0e009059fff4cc0e0091adeff679fe0090ea5ff000109facfb7000145e0dc9f4fdbabd80547a0df47a0e0032ea4ff45b2bd0301da9f000141c09f000141c09f41c0a0034cc0df12e893c2012adf9f01b8e0a00701a7ff000101d8dadf000101b09cf3000175fd9f0181edf00101d8dadf03fef4f40778c7ff02d1a2e00501e7df000103829fe100010aa19f99000107eddfffff07ede08080030de9c0ab0de9c0ac0304a9cfd311cd8ed00708d2ff36c2800d03dcff119a800f).1
set_option maxHeartbeats 0 in
theorem good4 : sharpCheck [([131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61],131072)] 64 [8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] 8192 packed4 = true := by decide +kernel

def packed5 : SharpCert := (decodeCert 64 69248 0x10e93bd0e93be0301ec9f01eca00307c5e100010e93ff0e94800301ec9f00014100014142030e93bd00011ffffd1ffffe034100010299a5e10ab6a5c4010190ecfd03aa92e00550ed817adbfa031ffffd359da1034142030e93bd0e94800501ec9f1080a00707c5e109b2820539fd01f3d6010e93ff0e94800301ec9f00014100011ffffd1ffffe034142030e93bd68a8dd0109cd9f09cda003479fe1479fe2031ffffd1ffffe0341000121da9d02d9cdfc010299a5e10299a5e20321da9d21da9e036f92df0190ecfe0509cd9f000108b49f08b4a00302baffff02bb8080036f92df32e995010299a5e103b7d0e40103c4ffff0001719fe897000121da9d87000105dea682ff05dea683800321da9d8721da9d8803719fe8970192fa85a0056edffbdf01dfffe3f8051bc4fc9f1bc4fca0030299a5e105dea5e20521da9d17b49fc40107fffe9707fffe980305ffffff08f2cf88036f92df03aa92e00709cd9f78e08005479fe1000108b49f00011bbcc7ff1bbcc8800308b49f08b4a00302baffff31fe91b70101bfffe10483b482071ffffd01a4dbb607410cbfed030e93bd0e94800501ec9f1080a00707c5e100017d1a91b30110ef8110ef82033ffdff000121da9d21da9e036f92df6f92e00310ef8100016f92df02fd9d980121da9d0ca1e3dc016f92df0190ecfe0510ef81018081e2053ffdff50ed82057d3ffefe051ffeff1ffffe050e93ff00016f92df6f92e00350edff000108b49f08b4a00302baffff02bb8080036f92df00010299a5e100011ddea2811ddea2820321da9d2be2dfd7016f92df03aa92e00710ef8102d2e7f30108b49f03e2d9b20103bb81e103c3b682053ffefd01c080e0072e92ff7f81800501ec9f000121da9d21da9e036f92df6f92e0030180ed9f0180eda00307c5e117c6820739fd1694ac0703e2ff0be2e007).1
set_option maxHeartbeats 0 in
theorem good5 : sharpCheck [] 64 [69247, 18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] 69248 packed5 = true := by decide +kernel

def packed6 : SharpCert := (decodeCert 64 542 0x107f5000104ef000114e714e80308c3000147ed1ae30108ff000103bcc7000126b7000103bcc7000103bcc703bcc80326b703e38005038c91000103e2ff00038c9106ef920510ef00015eb9000108dbff08dc80035eb95eba0331c500010e93ff0e94800308dbff08dc80035eb900010e93ff0e94800308dbff07f8fb010e93ff01d18aed0103c4ffff03c580800302baffff02ebcf8e012df70001048080c29f048080c2a00303efffbfe7049fe7c9fe032df702ecbce20307ffd09f04abcfe9f80105ffffff0dfffe980701dfffdf049affe0050e93ff0e94800308dbff16f080055eb909baba0531c50190800503bcc7000109ebff01b8cc010e93ff0acce8010ec09f000103c4ffff03c580800302acbfdf000107ffd09f07ffd0a00303c4ffff03c580800302acbfdf02acbfe0030ec09f02bb80800501dfffdf01eec080050e93ff0e94800309ebff1880800503bcc70da8c80526b700010e93ff0e94800308dbff0bb5b5011ffffd1ffffe030e93ff000103c4ffff03c580800303b3dfff03b3e08003679fdf679fe0030e93ff0e94800308dbff16f08005568100011ffffd1ffffe030e93ff02e58aab0103c4ffff000102a0afff000107ffd09f00010dbfa0df00010dbfa0df0dbfa0e00302a0afff6abd87fa0102a0afff03a994e50307ffd09f17dfa1800703c4ffff0de580a007049affdf07dfffe0050e93ff0e94800309b28117c6820539fd0001479fe1000106b1bf000106b1bf06b1c003479fe14dd1a2051ffffd679fe0050e93ff000175b3df75b3e00309ebff1880800503e2ff0dcf8009039d810890820b3ffd07c0800b3bc3018cb2071d15c809).1
set_option maxHeartbeats 0 in
theorem good6 : sharpCheck [([69247, 18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61],69248)] 64 [541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] 542 packed6 = true := by decide +kernel

def packed7 : SharpCert := (decodeCert 64 38 0xb011700016500010299029a03028d028e03018f01f605171b031d0001650001028d028e03018f000101c500016500011d00028d039105018f03bc0717000103c103c20365000108ff09800339c739c803029903c90126cf000103e2ff03e3800303b5ff03b680031dff000104efff04f0800303e2ff000104e9ff000104b68100010ea5ff0ea6800304e9ff0001138fff1390800304b68109a0820539fd000103b3fd03b3fe030ea5ff0ea6800304e9ff00011ffffd1ffffe03138fff1390800304b681000124aed1000124aed124aed2031ffffd44aed0050ea5ff1680d80104e9ff000102b6bff3000101da80d7000101da80d701da80d80304b0a2870186a9c10104b0a28704b0a2880309cfdc8f0fd9fef00701f38fdf04a9cfd40504b68117c6820739fd09e8a00703e2ff0dbd800903d3ff07b7800508ff003be10189b209028d04a80501a702d7051d02ac0905000103bb03bc0317000106a306a40305cf05d0031d000103b5000101bf000103b5000101bf04f60507bf000133c7000103b5000136fd36fe0301bf08c00133c700010eff0f800333c733c80303b500010eff000177e777e80305f3ff05f480037d817d82030eff0f800336fd45fe0501bf38be0707bf3ffe0904d71f8f0104d704d80304ef000108ff0001138f13900323ed0001138f000117ffff00010bfefb000124aed1000128e8ef000108beaf000108beaf08beb00324aed155d5f20714818100012ced8100010dfffe970dfffe9803019392df019392e0032ced8148b4b60314818140ee84050bfefb44aed00717ffff23fefc050780811f808205138f13900323ed36fe0508ff2cee0509c712c80524c7000105f3ff05f4800301fa8f01fa9003018f00010188ef0001018fff0298f005029fab0001029fab029fac0302adad000104ccd904ccda030195a506e5ba01018fff0190800305e1ff05e2800330df000117ffff18808003029fab000117ffff000101f7ffdf01f7ffe003029fab1a9fac0502869500013c8abf01a485930102d0a9ff02d0aa80031ca5c158b0820501ed9d0692e00701dcbf07efa00b10954bec11053c0717000101cb000104e300010bed00010bed0bee0304a1000104bf00028d16de0901e3089407055a0b).1
set_option maxHeartbeats 0 in
theorem good7 : sharpCheck [([541, 271, 43, 37, 19, 17, 13, 11, 7, 5, 31, 61],542), ([8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61],8192), ([541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61],542)] 64 [37, 19, 17, 13, 11, 7, 5, 31, 61] 38 packed7 = true := by decide +kernel

def packed8 : SharpCert := (decodeCert 64 34304 0x104d5f104d5f20305ff8d000104d5f108b7f50104d5f10697bb0305ff8d0ad5800501b6a500010ad4ff0ad5800301b6a502fef5030585d9000106bbff06bc800308e487000104d5f1000121a999000121a99921a99a0304d5f125ff8c0505ff8d000145ffb945ffba0315aafd3fe0cf0115aafd15aafe0304d5f1000146b0c946b0ca033a819d000146b0c9000148b5a5000146b0c9018ee5f0053a819d01a28c88050bfe9b000148b5a5000146b0c9000148b5a5000146b0c9018ee5f0053a819d00010186f08700010395ead706e48c0148b5a5000109d489f709d489f8030180b1e705e5c1ee090bfe9b01d4e5aa0915aafd02bcf5e8015baab75baab80304d5f16080aa0905ff8d1ffffe0701b6a50182d5010ad4ff000145ffb90183f1d7016ece8f000103b682b755def10105aab081188e97b20105aacffd0ad580800503b682b705d9bfd3036ece8f04a4d0c80545ffb901b4cdca0515aafd000105aab09f05aab0a00302d59fff000105aab09f0af4f2e00102d59fff07ffd0a005068bb29708e0d2980501c9f8c702e49e9d030ad4ff65ffb80701b6a50c8ba6050585d9000146b0c9000146b0c946b0ca0345ffb902c8dba40146b0c900012fff30800305f68ce0ed00012fff0bc6f7e6ba012fff30800305f68ce0ed05f68d90ee050288ecefd907fef9d0c80545ffb903d5cddd051ffffd01acb0820706bbff06bc800308e48719f5880b048ad900011ffffd1ffffe030fa0870001759fbf759fc003048ad913aae20504d59d000114e5c714e5c80333cfdd000101a1db81000107f8fbbf000103808287000138fe9bff00010edfebe7e100012df4a3a09f3cd48f88820507ecffffff07ed80808003038082873bfe9e88052df700010edfebe7e100012df4a3a09f3cd48f88820507ecffffff07f883c6ba030380afff04e2ff990305aab09f42bb91a90141a8fc9f41a8fca0035ca4bf348ab9e30107f8fbbf118080a00b01d5aadf09cea6a00504d5f100015f9a85000109bebdf9000119cebbf719cebbf8030186f0870996eaa7011ad5abff1ad5ac80030584d0f110a998fa091dff8d01f7ffe00905f3ff23f38e0f).1
set_option maxHeartbeats 0 in
theorem good8 : sharpCheck [] 64 [34303, 16381, 13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] 34304 packed8 = true := by decide +kernel

def packed9 : SharpCert := (decodeCert 64 128 0x126ff00013fcd00013fcd3fce034cb3000164bf000101a3a700013fcd0001018ce1000104e79d000108dff7000108e487000106bbff000108e4870fa0880508dff711c4800504e79d0dc79605018ce105f480053fcd01ccb0054cb30393ea0918fd00010287e7000105f3ff05f48003018c810001038eed000103fa81000104d59d0001038eed000103fa81000104d59d0bde8e0703ec97000111c3ff000101b6a500010585d9000111c3ff1880800703ec9715b098050287e700018c8112de900d18fd03ace80726ff01cc800914ff000101a3a700013fcd0001018ce1000104e79d04e79e03018ce1018ce2033fcd01ccb00565b10001038eed000108cf9f0bde8e0503ec9711cbdf0103ec9703ec98030287e7000101b6a5000101b6a501b6a6030de9e1000115a88315a884031ffffd1ffffe0301b6a55a830115a8835ab0db0149fdc549fdc60324d0c924d0ca0330d7b530d7b60315a88315a884031ffffd35a8820501b6a501b6a6030de9e10fa0880508dff7000135a881318b9a017787ff000101f8fbbf000101f8fbbf01f8fbc00305ffffff07f8fbc00555afdd000101f8fbbf0001098784df0001168780df168780e00301f8fbbf0b8080a00506d5afdd08ceab9e0555a7ff01aad7de0515a883000103c7bb97000103c7bb9703c7bb980304b1c0a700011fd3e19700012fbce09f2fbce0a00302b0e7f7000102dfdfffff02dfe08080032fff000102dfdfffff000104e1caffff04e1cb80800316bed08cff16bed08d800302dfdfffff02e5ed9ac7032fff02dfe0b0800507dee19ff107dee1cff20510cf988510cf9886034f9a8f1ac4f7fd010fe8ff8701b7fccdae0122d3e39f32bce2a8050dfffe9730d3e1b80901bfffe109b8fba2071ffffd01acb0820701b6a50001019fa5c5028794a5010bb2976ab6860149fdc5000101b6a2ff01b6a380031d9f88fd1d9f88fe0355a7ff01aad7de0736dea701d683ee0516c9d94da8820705f3ff1df4800901a4ff079980073bff0384a80929ff668007).1
set_option maxHeartbeats 0 in
theorem good9 : sharpCheck [([34303, 16381, 13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61],34304)] 64 [127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] 128 packed9 = true := by decide +kernel

def packed10 : SharpCert := (decodeCert 64 152 0x114ff000114ff000114ff158003059f1aa00514ff1995030aa700011e8b00011e8b1e8c033ffd5e8a0514ff00015e8900010af6c70af6c80307ffdf00010589d700010589d70589d8030af6c700014100011cd7871cd7880341420305899500014100010a93af0a93b00315eccd15ecce034142030589950589d8050af6c71080a00707ffdf1880800701a2b5000141000115ecc715ecc8034142030fffdd1080a00507ffdf000115ecc700017d000157b4a157b4a2033ffdff0184ac980128cdbf28cdc00357b4a100010195dee70195dee80328cdbf00010195dee701e0cba2010195dee70195dee80328cdbf01beaca80557b4a1018081e2053ffdff0197b2a2057d3ffefe050a92b7000101bfffe101bfffe2037d0001018081e100010195dee700010195dee70195dee803018081e10295e0ca053ffdff07d688980102d5dec902d5deca037d01c080e0070a92b70a93b60515ecc71ffffe0710809f37e5d00128cdbf28cdc00301a1c5d7069ae4f40102dff1ff02dff2800325ece701c7b2c00507ffdf2decc80701a2b510aaa805069dc90fbfe00714ff738a05059f000101c0c1000109d2bf000109a3e70001058fa1058fa2031ffffd1ffffe030589d702f58b010a93af0a93b00315eccd15ecce030589d70589d80309d2bf38f1d7011ffffd1ffffe030edc970edc980309a3e71880800701a2b5000115ecc715ecc80319a2b519a2b60306928b1aaaea0925dd01e6a0051fa739c807059f24c807).1
set_option maxHeartbeats 0 in
theorem good10 : sharpCheck [] 64 [151, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] 152 packed10 = true := by decide +kernel

def packed11 : SharpCert := (decodeCert 64 192 0x10685000105cf000118af0001068500011dff24860501bf000104d700010aa100010ef90efa030685000108ff09800304d7000110a71580051dff000136fd1bdd0108ff3ffe050ef900011df3000117ffff18808003078081078082031df31df40322893ffe050ef90efa030685000108ff0197d90136fd04c3950107b6ff07b7800308ff3ffe0514ff1e80051dff33800701bf34c00b02e1000134bf000107b6ff07b7800308ff0491b30102b0ef0ace8e0102b0ef02b0f00304beef00014100014142030fffdd1080a00506efdf06efe003018fff000110809f000102f3ff02f4800341000111978b000113c7bf13c7c00302f3ff148b8c054142030fffdd1080a00502b0ef000110809f000102f3ff02f480034100011d8bfd1d8bfe0302f3ff02f480034142030fffdd1080a00502b0ef12b1900504beef000111978b000102f3ff148b8c0510809f000111978b000102f3ff00010bf4f10bf4f20311978b18d086011d8bfd1d8bfe0302f3ff148b8c0541000111978b000102f3ff38b3cd010bf4f12493f0a8011fbffc811fbffc82030bf4f1019eb6dd0311978b000102a0bfdf168f8b0103dfc09f000107b6bdb707b6bdb80349c0df000107b6bdb7000101e8dfc5e701e8dfc5e80301f4abf8f701f4abf8f80312f4818712f481880307b6bdb70daae6d10349c0df07fffe980502a0bfdf0daef8930104c0fdf9000112f48187000111afb9f7000101aefcf29301c0acac8c0504c0fdf917b4ff820503bf809d000158a387eb58a387ec03019c88f18b019c88f18c031af3ff9f32ae90c20302a0bfdf0aa0bdf80703dfc09f06c9c0e00701dd8bdf07dd8be00702f3ff1ffffe0741148bce070fffdd248bac0906efdf16f08005018fff1880800907bfff0fbfe00934bf3dc00502e137a205079d2fc60d).1
set_option maxHeartbeats 0 in
theorem good11 : sharpCheck [] 64 [191, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 192 packed11 = true := by decide +kernel

def packed12 : SharpCert := (decodeCert 64 8192 0x16cdf00013cf700016cdf01a9d8054100013cf700016cdf000102aa9502aa96033cf7000101ed9d01ed9e036cdf01a9d8054101aa9a07249d00016cdf000104a5c100014100014142030fffdd1080a00507ffdf07ffe00304a5c104a5c20301ed9d0692e0056cdf6ce00341000104a5c100010ff7ff0ff880030887ff0888800304a5c104a5c20301ed9d0692e0056cdf000105f39900010be6b3000128d2af28d2b0030be6b30be6b4031499c91ffffe0505f39905f39a0310fce500014b80c700010493b2b70782d1b20104deb2ff04deb380030381ccdf07dfffe00716efff16f08003018fff000101a1ccff01a1cd80036db7f1000102a58fd702a58fd803258ff94984b60102a58fd702a58fd803258ff9258ffa036db7f10192c7ec0529f5bf000101a1ccff000101a1ccff01a1cd80030197adb102b8fab20560d2ad01f7ffe00706ffbf1effc009416da205249d0191c00712df000101a9d7000101a8df01a8e00305d5e700014142030fffdd0fffde0307ffdf07ffe00303abd1000110809f11b9c7014101e2e0e2010494ad810494ad82031ffffd1ffffe034142030fffdd1080a00507ffdf04d48786010494adff0494ae800337feff5df0a80303abd11babd20702aa9505d5e80501a9d706ffc00541000101a8df01a8e00305d5e702a3a6010887ff0888800303abd100010ff7ff00011ffffd1ffffe030ff7ff0ff880030887ff000101f7ffdf01f7ffe00303abd11babd20702aa9505d5e80501aa9907808205249d0001089f08a00307ffdf00010ff7ff0ff88003089f00010ff7bd00014100014142030ff7bd0ff88005089f0fffde0507ffdf0888800507a49f0fa4800512df01e1980908ff01ada00b).1
set_option maxHeartbeats 0 in
theorem good12 : sharpCheck [] 64 [8191, 367, 257, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed12 = true := by decide +kernel

def packed13 : SharpCert := (decodeCert 64 2096894 0x12fa9f7000101c080c701c080c8032fa9f77dd68e0301a2a687000101dcdecd01dcdece0301efaabf000101dcdecd04dfc0f9e20148dfdff7000106c8dfffff06c8e08080030197a083ff01dfffe3f80516a39dd1188ab88e0301dcdecd04c1ff970301efaabf03cc898e0501a2a6870391d0c80502d6ef97000125a1ffff66bd80d00148dfdff748dfdff80325a1ffff37ceb4a40329be979f00010197bff7970197bff7980348bfecdf0197a084800717fffc9f36fbdee60305e8bfdf08fdb5890317c09f00010caab59f028b87dc011187ffff000112f88287000106b594df000121e09edf00012895b3bf2895b3c0030caab59f000106b594df000121e09edf00012895b3bf2895b3c0030caab59f34bfe8e0071187ffff000122cfe8e1000129be979f000122cfe8e14c8e80820522f7fffd45c7e8e00512f8828758bfeae80b07fffe97000102d3c1e5975af7e5a70101eb94aaff000104bed6909704bed690980331a9efe700010493c1ffff0493c280800301eb94aaff000104fffea9b704fffea9b80305fed6aaff05fed6ab800331a9efe7029cbe9ae80518dfe59700015deea9e500015deea9e55deea9e60301c0809ae7000104bed6909703f3a2c6ad0101c0809ae708b698cdb30101c0809ae701c0809ae80304bed6909705fed6ab800531a9efe7000104fffea9b71fd3d9f7f10104fffea9b704fffea9b80306b0809ae70baffec4a00518dfe59707a6cea9e60b22adffff0caab8c6db0105fed6aaff05fed6ab80036cb7d4ff0488ccf9cf0302f3ffff00015deea9e500015deea9e55deea9e60301c0809ae7000101c0809ae701c0809ae80302d3c1e597000101c0809ae7019eaee88b0101c0809ae701c0809ae80302d3c1e5970493c280800501eb94aaff000125e7a3a6c700011afeb2f9911afeb2f9920327d0e6a285000127d0e6a28527d0e6a286030697f3bdb7000148e78cd8cf48e78cd8d00325e7a3a6c753cffd86860701c0809ae707d5c5f5bea20127a7a3c1af2eb59f8e890304bed690972be5f9d1c80731a9efe700012de8d9dfbd00012c97a3c1af59fffda0ee053e81e59707cbf0a9e60d29be979f000108de8fb5fb00015deea9e5000102a09d000108de8fb5fb04a3a1e5f8015deea9e509bc8080800701c0809ae7139cd5fbd50101c0809ae701c0809ae80305d7bffcb710d3bdf7820906b594df00010bf69587e500010697f3bdb7000119f18e9ee100012de8d9dfbd000119f18e9ee147d9e7fea0050bf69587e52bff96e4800701c0809ae7000127a7a3c1af27a7a3c1b00305ddf5919713948ab3e6075a8ad49f06b7ffe5b81305ffffff3eaab5c00b018081e105c0819a0b).1
set_option maxHeartbeats 0 in
theorem good13 : sharpCheck [] 64 [2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 2096894 packed13 = true := by decide +kernel

def packed14 : SharpCert := (decodeCert 64 9344 0x10aef000141069abf014142030ff4ed00010aef1080a0074de70fd9ff014de74de80307b1f700011185a9000101fcf100017cfb00011185a913ff98070ff5af0b9dec010ff5af0ff5b0030aef00011185a900010bc5b900017cfb00011185a91dc7e0074100017cfb00011185a900010bc5b900017cfb00011185a91dc7e007411282e8070ff4ed00014108e3ff011ffffd1ffffe034142030ff4ed0ff5b0050aef2185ca094de7000113ff9713ff980310809f00011ffffd1ffffe034100011fe081000101ecbdff000101ecbdff01ecbe800301a09fdf038cdde0051fe0814e9ee4031ffffd3fe080054142030fffdd1080a0054de710ce880507b1f72985aa0b0281ff00011185a9000101fcf100017cfb00011185a913ff980710809f00017cfb00011185a900010bc5b900017cfb00011185a91dc7e0074100017cfb00011185a9000102b89d000102b89d02b89e030bc5b900010dfdd70dfdd8037cfb00010efad30efad4031185a91ffffe09411282e8070fffdd2282c6094de7000113ff9713ff980310809f000103acbde103acbde2031ffffd1ffffe034108bda4010fffdd1080a0054de710ce880507b1f700013ffefd3ffefe0302b79f0498e7013ffefd3ffefe0302b79f02b7a00309c8c7000109c8c709c8c80301fcf100013ffefd3ffefe030dfcd90dfcda037cfb0001018081e1018081e2033ffefd3ffefe030bffe713c5cd0102f9ed0ef9d6051185a9000117c09f17c0a00301bfffe1000102d6ef97000117c09f000101a2a68701a2a6880302d6ef97000117c09f02eeafb80501bfffe104aeaf9a077d000101a2a687000102d6ef97000117c09f000101a2a687000101a2a68701a2a6880302d6ef97018d95c90117c09f0490d5c007018081e1003ffefd05d0d6a00b02b79f000102eeafb7000102eeafb702eeafb80301c2b7ff04b0e7b80509c8c71de49f010490d5bf0490d5c00301cc80c70393e1990301fcf102a6d1fc0101cdfdb901cdfdba037cfb000102eeafb700010391d0c775cdc50101dcdecd29aea6860106a39fc906a39fca0301dcdecd06afedae030391d0c704eeaf960502eeafb7068080800501cefab505b1b6cb051185a901dfffe00f17ffff37ff800d0281ff2b87aa0b01aab700011185a900017d7e030ef9d50ef9d6031185a91185aa030ff5af00017d65d9cd013ffdff3ffe80037d09b9be031ffeff1ffffe050ff5af0ff5b0030aef00011185a900011fe0811fe082030efad300011fe08157dadc010efad32edad6051185a91ffffe054100012edad52edad6031185a9000101a1c9ff000106ee81ffff06ee828080032ff3abff40a8c8ff8501079df5abff079df5ac80034a92d49f7a8680a0050ff7ffff42c7a99d0301efaabf3de8c69f0105b0f59f0d9ad7c2053fdfff01e1aa80054114d0d0050ff4ed37eee3010aef2185ca0906d8d100011fe0ff00010181ac810001048fab9f000106e3c2f706e3c2f80307a5e2ff07a5e380030181ac810590d7a205209dfd01b6a88e010396b7df0396b7e00305b0f59f05b0f5a0031fe0ff01c1ab80070ef9d536fdf90127de9b56b8f20701a78d000101aa9f0001048fab9f62e9a20101aa9f0490d5c00501a09fdf000102b8aadf00010887fc9f0887fca00302b8aadf02b8aae0030faeffdf36f2d7de0105b0f59f17989fe00757dfff01f9aa800703acb72cb1e20d24c700017d7e031ffeff1fff800310809f00011fe08102d199ff011fe0811fe082031ffffd3fe080054100013fe0c13fe0c2030fffdd1080a0050bd0df1bd1800503e5ff14d7a70f).1
set_option maxHeartbeats 0 in
theorem good14 : sharpCheck [([2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],2096894)] 64 [9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 9344 packed14 = true := by decide +kernel

def packed15 : SharpCert := (decodeCert 64 131072 0x104d7fecb00010b96f5e3000104d7fecb0feef4b0051080abff000104d7fecb00010fa885b300010fa885b30fa885b40304d7fecb14808480051080abff14d8aacc0502fff6ff000104d7fecb000104d7fecb04d7fecc031380a2ff17d8a1cc050183d8ff0001148083ff14808480030887fc810001148083ff00010188ada0850188ada086033be99ff73be99ff8030cf6bfff00013be99ff73be99ff8030cf6bfff0cf6c0800322adffff00013be99ff73be99ff8032fa4bfff2fa4c0800360f1ffff00010490c7edf9000101efb8b28d25b2ae90010490c7edf9068080a088053be99ff7000104f7d38081000104f7d3808104f7d38082030188ada0850c9fa3d6b70104a1b3fff703f2c1ead0c401068080a0870aa1b4a080053be99ff706bbe9c080070cf6bfff000101efb8b28d000101efb8b28d01efb8b28e030490c7edf90392aaadab0116c2e8a08716c2e8a0880348dfdff706c8e080800701839fffff05dcc7cdf209148083ff01a496c480090887fc811c8880820507f8affd000160f1ffff000101c496bffd01c496bffe030cf6bfff0cf6c0800301839fffff0183a0808003148083ff0001068080a087000101dcdfff97000101dcdfff9701dcdfff9803068080a08707dce09fa0053be99ff7000101dcdfff97000102c4d480df000102c4d480df02c4d480e00301dcdfff9704a1b3fff80504f7d3808100011d969ffdc755cce99d920102adbb9fe6c702adbb9fe6c80306d4b2ff9923ead2fce20501c496bffd0898c9bf98070cf6bfff000101dcdfff9700010ee68880e702efc89bb90101dcdfff9710c2e880800506c8dfffff08a5bfff980522adffff000110c2e7ffff10c2e880800306eb8dffff06eb8e80800374f283ff07e08084800b1080abff0184f2b0800702fff6ff000101aaa0a6ff01aaa0a780030183d8ff1483fc8009029f9fff00011080abff000101c496bffd01c496bffe030cf6bfff0cf6c0800301a7a0afff01a7a0b0800306a2efff16a39c8005039ce0e7000162f0f9ff000101c080e8ff01c080e9800303b7d29781000101c080e8ff000101c080e8ff01c080e9800303b7d2978104f7d380820501c496bffd04fbe8d780050cf6bfff000101c080e8ff01c080e9800304fbe8d6ff1cc1fda29c010cf6bfff0588df9780050187b18fcf0194a7cfd0050b96f5e3000101c080e8ff2afe8dc90101c080e8ff01c080e98003049abfc2a710c4d18e870101c080e8ff42fcebe2f701049abfc2a705dac0aba8050280e7da8b07dba885b4071e97fbb3018c9feb980706b7ff9724cffacc0f).1
set_option maxHeartbeats 0 in
theorem good15 : sharpCheck [] 64 [131071, 50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed15 = true := by decide +kernel

def packed16 : SharpCert := (decodeCert 64 8192 0x124c7000102c1df000101ed9d01ed9e032987000101cb9900010281ff0282800301aab701aab80301cb9901cb9a0301c495038fb0054499000101ef9f000112df000101ef9f000112df0282800501aab70001018fff0190800301ef9f000101ef9f01efa00312df0001018fff0190800301ef9f000101ef9f01efa00312df0282800501aab703acb80724c700010281ff0282800301ceff01cf800302c1df000107b1f707b1f8030281ff000107b1f7000107b1f707b1f8030281ff09b3f80502a3c1000158d7000107b1f71bc9dd010ff5af00010ff5af0ff5b00358d71af7b60110ce8710ce880307b1f7188080070281ff00011dc7df1dc7e00310ce87049ad1011ffffd1ffffe0310ce8710ce880307b1f700011080abff000101a7a0afff01a7a0b080030dc0eb811dc197820502b6e4fd038df3ad030281ff1a82800702a3c10cb0920901ed9d0692e007298700010281ff1380f2010281ff0282800301aab7000116d8f116d8f20301a78d02e4ac0116d8f100011feef2b71feef2b8032df700010da4bfcb0da4bfcc03528bc287528bc288032df72df8030483cfff03b1feed0107f882850001528bc287528bc288032df73f8ebae4010483cfff0bfbfffe0702d4f2ff00011feef2b7000177dad6e90001048080c29f048080c2a00377dad6e977dad6ea0302f8a4e8fd03efffbfe8052df7019bac8acc0106d8c2ff26c7e3b00707a78d9f0dfffe980901f6d8d104c3b5aa0301a78d188080050281ff00011ffffd1ffffe031a81ff1a82800301aab704d3c60701cb99000117ffff0004f7d11cf7d20501c49506bbe80944990780820f36fd0008ff0493c80d).1
set_option maxHeartbeats 0 in
theorem good16 : sharpCheck [([9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],9344), ([131071, 50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed16 = true := by decide +kernel

def packed17 : SharpCert := (decodeCert 64 16382 0x118df0001088bdf088be0030ecbbf0001088bdf088be0030ecbbf0ecbc00318df0ee4a005018fff0001088bdf000102f79702f79803088bdf088be0030ecbbf0001088bdf00010fe8bd0fe8be03088bdf088be0030ecbbf16d7a00518df08b7a90102f79702f79803088bdf0985b80102f797059981011097bf1097c0030cf1a5000105eeaf05eeb0031097bf000105eeaf00017ec4877ec4880301ba91b101ba91b20305eeaf05eeb0031097bf1685f0050cf1a51d88e60502f7970fe8be05088bdf0b82f8050ecbbf31f1ec011fd181000101a0aedf01d8dda6011080abff1080ac80030f9ffeff0f9fff80031fd18101bfffe2051ffffd3fd18005088bdf59b7e6010ecbbf16d7a00518df18938607018fff188080090282f7000116d79f000116d79f16d7a00318df000102f79700011d88e51d88e60302f79706e38b0316d79f34cac10118df19e79807018fff000102f797188385011d88e5000105eeaf25fffd0105eeaf05eeb0031d88e522f7960502f7971ffffe0516d79f000128fea8ff28fea9800304ddb4870001758bf3ff758bf4800304ddb48704ddb4880303aeabf7000128fea8ff00016af3eff76af3eff8034c8dcaff000102c7f2c7ff000103b88dd887000102dfdfffff02dfe080800303b88dd88703b88dd8880302c7f2c7ff068080a088056af3eff7000102dfdfffff08a4a5af98900102dfdfffff06ab94c3a00303b88dd88702d0b5be83960103b2e6b7f709cad49080074c8dcaff03fef482f80728fea8ff758bf48005088bdfff318a89800505d49bff0001068080a087068080a088036af3eff70280c1b3d30102dfdfffff02dfe080800306eaf48fff06eaf4908003758bf3ff01dfffe3f8050ddffbff12e2cbc80302a0afff000107bfe99eed000101ffba81afed01ffba81afee03129fc99eeb129fc99eec0307bfe99eed07bfe99eee0302dfdfffff01d0e6fda3cf010a9fc99eed0c9c8488ec0307e08083ff11ffc9a2ee071080abff25c0aeb3030ff6a79f1ff6d3a00b01a8df1af798070282f71a82f80904fd8908a8e209).1
set_option maxHeartbeats 0 in
theorem good17 : sharpCheck [] 64 [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 16382 packed17 = true := by decide +kernel

def packed18 : SharpCert := (decodeCert 64 12242 0x10282f700010282f70282f80303d2ef00010282f700010282f70282f80301a8d900010282f70001018fff019080030282f70282f80301a8d903abd20502aa9505d5e8073cf700010282f70282f80302a2c900010282f707ab8b010282f70282f80302a2c904a5c20501ed9d048fe8052dfd000118df000118df18e003018fff000118df000118df18e003018fff01a8e00505d5e700014100014142030fffdd1080a00506efdf0893e103018fff000110809f00014100011ffffd1ffffe034142030fffdd1080a00506efdf22e5b4017d0abe8a01018081e1018081e2033ffdff0890dacf010dfffe970dfffe980301bfffe103e5c7f6037d3ffefe051ffeff1ffffe0510809f05e5d8e2010dfffe970dfffe980301efffff03d2b2f10306efdf16f08005018fff1880800703abd100013ffdff3ffe80037d7e031ffeff1fff800310809f18d5e7010babb11babd20502aa9509d8ac073cf700014100014142030fffdd1080a00507ffdf32d7c6017d000103fd849f03fd84a003018081e1018081e2033ffdff000102cbdb9d000103fd849f000129bbb3df00014ab6bc9f4ab6bca003358ee0f7000105abf1d7c705abf1d7c80301f4bdb8b701f4bdb8b803358ee0f76e86ade2030bd99ae70189a3849101029ef1bfff22e7a8d6a80117ffbfbfff17ffbfc080032fff1abad2c49e0117ffbfefff17ffbff0800325eec89f05f281d48c0118a5aeb89f18a5aeb8a00306fac0c7df07a0afc0800740e7fbdf02dfd9bbe0051ce8c4bf01878bf4800901bfffe10888dfa0077d4496a6051ffeff1ffffe0510809f000102cbdb9d000103fd849f000129bbb3df13fde99301358ee0f70195c7e5be0101f4bdb8b701f4bdb8b803358ee0f73bcafe87030bd99ae70001029ef1bfff3591edeec90140e7fbdf02dfd9bbe0051ce8c4bf01878bf4800901efffff08b8dfbe0707ffdf188080050692df0fe099052dfd07e9be0b3fa30020ab07a0ae0d).1
set_option maxHeartbeats 0 in
theorem good18 : sharpCheck [([16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],16382)] 64 [12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 12242 packed18 = true := by decide +kernel

def packed19 : SharpCert := (decodeCert 64 6122 0x12dfd00012dfd2dfe035fcf018dce0503f1000101ed9d01ed9e032dfd000104a5c104a5c20301ed9d01ed9e032dfd2dfe035fcf018dce0503f103f20312df000102aa9502aa96036af5000105d5e7000103abd177920103abd103abd20302aa9505d5e8056af506c0de055fcf01cac60503f10001088bdf000102f79702f79803088bdf088be0030ff49f000102f79700011d88e5000105eeaf000119e2d119e2d20305eeaf05eeb0031d88e522f7960502f7971ffffe05088bdf00010cf1a5158cae011685ef1685f0030cf1a50cf1a60302f79700014bdce14bdce2031097bf1ec8e9014bdce1000174a2ff0001678aa9678aaa0317b9dd0001678aa900012fff30800306ee81cfff06ee81d0800329ad89bd00012fff01bfde9e93012fff3080030797aed9bd0797af89be0508fffce10001058a8ee89f08ceb690a201058a8ee89f058a8ee8a0032fff0699f7e0ea01058a8ee89f000102abffd9a9ff0001058fefabba8707bfedebb3af01019183bdffff28a8ab8f8ffe0102e6fbffffff0bb3eec2e488092fff058a8f98a0050282f88287018de6a8ad9501078d879aa7078d8adbc903059db6d4970caabdeec0095cd2b5f7018effbc9807678aa902a8fff80317b9dd7ec4880574a2ff018bdcde054bdce101bfffe2051097bf5bf4a2050cf1a5000101ba91b101ba91b20305eeaf26fac00101bfffe101bfffe2031097bf00010581bbf722fc8c8c0117a2969f17a296a0035de5ff000108fffce1000108fffce108fffce2033fd0fddf48d0fac20517fffc9f17fffca0030581bbf705dfa1f8057ec487000166d0f6e166d0f6e20301d097a107d097a2070cf1a522f7960702f7971ffffe07088bdf17f49e070ff49f1af798070282f7000102f79700014bdce14bdce2031d88e520f0e30105eeaf36dec6011d88e522f7960502f7971ffffe051a82f71cfa9005059db51fa0ae0903f103f20312df16d20508ff00016da168bb013cf7000101ed9d01ed9e036da101aa9a0520ab0003f1000104a5c104a5c20301ed9d01ed9e036da1000102f79702f7980316efff16f08003018fff0ac6bd0102f79702f7980316efff00010cf1e70cf1e80302f79700011096fd00014bdce14bdce2031096fd1096fe030cf1e7000105eeaf2c88c80105eeaf05eeb0031096fd000101ba91b101ba91b20305eeaf000101bfffe101bfffe2031096fd1685ae050cf1e722f7960702f7971ffffe0716efff19e79805018fff1880800507808109b2c70520ab00010acfcf830acfcf840303f10191c00712df000105d5e7000103abd1000110809f00014100010fe8ff0fe980034142030fffdd1080a00507ffdf1880800503abd105b4be0302aa9505d5e80501e19707b7800508ff01ce9d0b04d7000101b7e501b7e60302a2cf02a2d003029b95000104a5c70685d7014b91000103fd849f03fd84a00301dfffdf01dfffe00317ffff188080034b9106fa8b0303dab504a5c805029b9506c0de055fcf02fae60503f102f0d4011bdf000106e9df06e9e00304a5c70a9acc0107ffdf000110809f00010fe8ff0fe980034103f8ea011096fd1096fe030fe8ff0fe980034142030fffdd1080a00507ffdf188080054b91000110809f00010fe8ff0fe98003410dded1011096fd1096fe030fe8ff1384ef034142030fffdd1080a00507ffdf10a8b6011095ff05d2bce901018081e1018081e2033ffefd55fca6031095ff109680030fe8ff000103fd909f0001159cdd9f0001159cdd9f159cdda00333b6d497000148d3b1b748d3b1b80348deabdf00012fff3080030789b1ffff24baf9c5b90148deabdf07d290abe0052befa4bf01bda181d80901bfffe105bd9082057d00010282efdf1287deee010282efdf0282efe00303fd909f00010dbbd689000133b6d497000140f2aaa140f2aaa20374cdd09f01b5bffac20701c080df07c080e0071ffeff56b4950517ffff37ff80074b9118cb920703dab50ca5a807039ab707c0800504d724aa070bbd2fe80b).1
set_option maxHeartbeats 0 in
theorem good19 : sharpCheck [([12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],12242)] 64 [6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 6122 packed19 = true := by decide +kernel

def packed20 : SharpCert := (decodeCert 64 12554 0x1088b9d088b9e0307f4bf07f4c00306d6ff06d7800301a8df0001410001414203088b9d088be00507f4bf0db4810306d6ff0001088bdf088be00307f4bf0001410001414203088b9d00011097bf1097c0030fe8bd0fe8be034100011097bf0196f98901228981228982031097bf29ce92030fe8bd1ffffe05414203088b9d088be00507f4bf1080a00706d6ff0ecbc00501a8df07ffe0050282f700010fffdd0fffde0306d6ff000110809f00014100011ffffd1ffffe034142030fffdd1080a00506d6ff16d7a00501a8df00017d7e030bffe7000113ff971fff800510809f00010fd7a9000112b1d700010fd7a9228982051ffffd2fd7a8054100012fd7a7000139aab539aab60312b1d700010fd7a9000139aab52ab4d90139aab554ef990312b1d71de1c1010fd7a95bb3b8071ffffd43e0a107412fd7ea050fffdd1080a00506d6ff00012289ff228a80031ffeff000122898100010dfffe970dfffe9803019df6df019df6e0032289813af9e3037d000105ffffff0680808003018081e1018081e2031df4fd000107fffe97018ba4c90107f49e870001048080c29f048080c2a00303e88ba1df03e88ba1e00307f49e873cd8e19f0307fffe970ff49ca00505ffffff0dfffe9805019df6df01b8dac30322898100012fff30800305fffff08705fffff088036af3eff700012fff0cc8cea59c012fff30800306eaf3dfff06eaf4908005758bf3ff01dfffe3f8051fbffc8123fdc2d6037d4dd0fb071ffeff4289800710809f03dbc2a887016af3eff7000106eaf48fff06eaf4908003758bf3ff01dfffe3f8051feffc9f20d6f58f0306d6ff36d6a00701a8df188080070282f70a82d80703d2ef000102b7ff02b880031fd1ff00011df4fd14f38e0102b7ff1bd8f8011fd1ff3ffefe071ffeff02f7d8a90107dfffdf07dfffe0031dd5e75da6e80701c88d08c6d609).1
set_option maxHeartbeats 0 in
theorem good20 : sharpCheck [] 64 [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 12554 packed20 = true := by decide +kernel

def packed21 : SharpCert := (decodeCert 64 8192 0x101aa9901aa9a031df3000101aa99000105d5e738fc0103abd1000117ffff0001329fff7896e901019df6df00011080abff00015289aeff5289af80030f9dc6ff1f9df38005329fff01d096e0050fe8ff0f84a4c2011080abff00016e979dd500016e979dd56e979dd60304ecdadfa1000105daf1fcf705daf1fcf80302958eb38707f080b080070fdfcfff1fdffc800517ffff5a89800703abd11babd20502aa9505d5e80501aa99078082051df301c88e0502b7000102aa9502aa96036af5000105d5e7000103abd1000103abd103abd20302aa9505d5e8056af506c0de053fa3000101a8df01a8e0030282f7000101a8df000101a8df01a8e0030282f703abd80503d2ef0001088bdf088be0030ff49f0ff4a0030282f701a2f9a90117ffff188080030282f707d3d80301a8d90001088bdf4fdbd6011097bf1097c0030fe8bd0fe8be03088bdf088be003139ff11babd20502aa9505d5e8076af500011ec0dd1ec0de033fa3078082091df30002b701cac60903f102d9ec011df3000110809f00014100014142030fffdd1080a00507ffdf18808005079df5079df60302b7000107ffdf05e9af01088bdf088be00307f4bf0001414203088b9d00014109fdce010fe8bd0fe8be03414203088b9d088be00507f4bf0fffde0507ffdf0ff4a0050282f7000110809f00014139a0014142030fffdd1080a00507ffdf000113ff9700015bb3b75bb3b8037d00011bb5b700011bb5b71bb5b8033ffdff000164cca964ccaa031bb5b716a4900164cca901c098e0011bb5b7018081e2053ffdff5bb3b8057d5bb4b6070bffe761b6b9010c80e50c80e60313ff971ffffe0710809f000164cca964ccaa03018bb3d5018bb3d60307ffdf2bff98070282f71a82f807059db50fa08e0703f1249e071bdf3ffe09).1
set_option maxHeartbeats 0 in
theorem good21 : sharpCheck [([12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],12554)] 64 [8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed21 = true := by decide +kernel

def packed22 : SharpCert := (decodeCert 64 8192 0x13fa3000101b7e500014b914b920301b7e501b7e60302a2cf03dab605029b950696f20104a5c700010196df00010196df0196e00316e99f188080054b9100010196df00010196df0196e00316e99f00010184dadf00010184dadf0184dae00373a4ff01f7ffe0054b9118cb920703dab51080cf05029b9506c0de053fa302daba0520ab5fd00503f102bbde0102dab902daba0320ab00010282f700010282f70282f80302a2cf00014b910001410001414203088b9d088be00507f4bf0fe2c80307ffdf07ffe0034b914b920301b7e500010fffdd0fffde0307ffdf07ffe0034b9100010fffdd0fffde0307ffdf0295e20110809f000101bfffe101bfffe2031ffffd1ffffe03410001088bdfff0001088bdfff088be080030ff49c9f17fffca00525e2bf0001088bdfff088be080030ff49c9f00016ecdd09f6ecdd0a00325e2bf1099fee00502dcdc810001088bdfff000107e08083ff07e080848003088bdfff098784df0312f6dae11b82bae20504ddc19d08eaa98d07410788cf030fffdd1080a00507ffdf188080054b9108caf20501b7e50282f80502a2cf04a5c807029b95000110809f01eee3014168d697011ffffd1ffffe034142030fffdd1080a0050195ff00013ffdff3ffe80037d7e031ffeff1fff800310809f1bce9e010195ff1196a00506e9df0001028280f7028280f803018081e1000101dd999f01dd99a00301fb83a70001028280f7000108a5e0d705e0c6f50101dd999f000103f68f87000103f68f8703f68f880308a5e0d715b6e2fd0101dd999f0df989800701fb83a726da9ed8010bfdfd9f0bfdfda003028280f70dfffe9809018081e104fd8682073ffefd01c080e00537feff37ff800306c0dd1ec0de095fcf07a0ae0903f1249e051bdf3bce05).1
set_option maxHeartbeats 0 in
theorem good22 : sharpCheck [] 64 [8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed22 = true := by decide +kernel

def packed23 : SharpCert := (decodeCert 64 4194272 0x4dcfd9a0125e2bf000104ffd99f04ffd9a00325e2bf25e2c00301c9c7ff000104ffd99f04ffd9a00301efaabf01efaac003039291b700012df72df80302fff6ff000104ffd99f000112f8828712f88288032df7000112f88287000102aacbff000112f8828715a2ce88052df712f8b0800502fff6ff00010380a4f70380a4f80304ffd99f07fffe980725e2bf00012df72df80302fff6ff00010380a4f70380a4f80304ffd99f00012480828724808288032df7000124808287000136abf8a5000136abf8a536abf8a60332ad869f0ba6d2960136abf8a5000124a0939f24a093a00301fd889097000124a0939f00011ed883ff000124a0939f42f897a00501fd88909702a1a8a3b80502b7d5c5b900010282f8b2870282f8b2880301fd88909700010282f8b28700010282f8b2870282f8b2880301fd889097048080c2a00502b7d5c5b904b4ddd5d20536abf8a504eb89cdf80732ad869f01d79096a6052bd0f9df0001048080c29f0eccfedfce01048080c29f048080c2a00302ee81bddf06ee828080055dfdffff02b29ec39e032480828701b8a9faae092df72480b0800502fff6ff000102ee81bddf02ee81bde00332ad869f00010282f8b28700010282f8b2870282f8b2880301fd88909700010282f8b2871693f0e6fc010282f8b2870282f8b2880301fd889097048080c2a00503a0aec3ff07a0af86a0074fd0fbe70181fe8288050380a4f707b095980304ffd99f07fffe980725e2bf08a5b2e00701c9c7ff00012df7000115a2ce8715a2ce88032df730dba40302fff6ff00010380a4f70380a4f80304ffd99f000115a2ce8700012bd0f9df2b9e979a010eddb3ff0001158be1e100010282f8b2870282f8b2880301fd88909701fd8890980303a0aec3ff03aba7c3be03158be1e1158be1e20325a2cbfd3aaeade00515a2ce874fd0fbe8072df725afd1e8012bd0f9df08e6cff0010eddb3ff0001158be1e103afaadcf601158be1e1158be1e20325a2cbfd3aaeade00515a2fbff4fd1a9e00702fff6ff1df483b70104ffd99f1da2cca00901efaabf09efa8d809039291b70d818c980b6783e7000107ffd09f4df7c8012df7000158d0f8c958d0f8ca032df74ed7830307ffd09f07fffe980505e8bfdf0de890800517c09f068080800b).1
set_option maxHeartbeats 0 in
theorem good23 : sharpCheck [] 64 [4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 4194272 packed23 = true := by decide +kernel

def packed24 : SharpCert := (decodeCert 64 8192 0x14499449a0320ab00012987000104f500012987000165ff66800304f52dfe053fa300013cf700012987000165ff66800304f500013cf70001298700015e955e960365ff66800304f56af6073fa301aa9a0920ab018dce0903f10001449900012987000144996da20520ab00012987000104f500012987000104f52dfe053fa3000102c1df000101ed9d01ed9e03298751a00101c49501c4960304f5000102c1df000104a5c104a5c20301ed9d01ed9e03298702b0c90104f7d104f7d20301c4950391eb0304f502efde073fa303af820920ab018dce0903f168b80712df5eee0120ab00016af500016af56af6033fa300010284e7019ca80102aa9502aa96036af5000103d0ff00010284e7000103abd1000117ffff1880800303abd103abd20302aa9505d5e8056af506c0de073fa303af820720ab01cac60703f1000103af8103af820320ab000101ce8701ce880302efdd000103d0ff00014100014142030fffdd1080a00507ffdf07ffe00303d0ff03d1800302efdd06c0de053fa30001088bdf0001019ceb019cec030fe8bd0fe8be03088bdf088be0030ff49f00011185a903e5d4010efad300011fd1811fd182030efad30efad4031185a91ffffe05088bdf0001019ceb6dfdcd01019ceb08d49d030fe8bd000101bfffe1000117c09f000103f9959f000117c09f0490d5c00501bfffe1028e89c6050efad3000105ffffff068080800301cefab5029fa4e803019ceb00012fa9f700012fa9f72fa9f803039291b70001019a9e870001019a9e87019a9e88032fa9f7000101c080c700012fa9f701efaac005039291b704dbd9b8076783e700010581bbf70581bbf8036783e76783e80317c09f0001d097a1069096da0b0fe8bd01dfffe009088bdf19918a070ff49f2985aa070282f709a5011185a900015bb3b700017c8cc9000104f5a1e904f5a1ea035bb3b701d7c082050efad3000106e4cca906e4ccaa036aae8b6aae8c031185a97bb3b6071a82f72b88a20504fd891f80820920ab03cfae0703f1249e0512df36fe0708ff3ffe09).1
set_option maxHeartbeats 0 in
theorem good24 : sharpCheck [([4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],4194272)] 64 [8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed24 = true := by decide +kernel

def packed25 : SharpCert := (decodeCert 64 1532 0x104d700010aa100010ef90efa030685000108ff09800304d7000104d704d80310a71580051389000112df000112df12e00308ff1be00504d700011bdf1be00304d704d8030aa100011df31df40306a900011df31df40306a906aa031bdf228a050ef90efa03019b00015fcf5fd00303f1000104f504f6035fcf5fd00303f103f20312df05c20103f103f20312df12e00308ff0004d70bf80103f103f2031bdf0004d720b8050aa1000102b700016af500016af56af6035d9701c88e0502b7379e0303f1000102b7000106c0dd06c0de035d9701b0ed0302b7189a0303f106aa051bdf000ef9318409019b2fe80d04e9000108ff0001249d5d8701249d249e0312df33f901249d129001249d249e0312df36fe0508ff3ffe0704d70001249d00014b9100014b914b920303dab504a5c80502dab902daba03249d249e031bdf3ffe0504d704d8030bbd0004e91e80091389288a0b0af5000112df000112df12e00308ff0001449900014499449a03249d000101bac701bac803449900010391ff00010391ff0392800301bac7000104f7d104f7d20309cd000104f7d14b909201308fdf308fe003018ff081018ff082031ffffd30cbdb0317ffff1880800304f7d10990e20309cd0581a00501bac701f8b60544990590e207249d68b80512df56fd0101fee101fee203249d000105819f00014100014142030fffdd1080a00507ffdf07ffe00305819f0581a00302a2ff07a4a00512df36fe0508ff018498090ef9000106a9000105819f000117ffff1880800305819f0581a003029cd5079df60506a906aa031bdf000101fee1000103faff00011484ff28f8a7011ffffd1ffffe031484ff1485800303faff188080050780810afb82053ffd02bee0050ef93184070685000102a2ff02a3800312df000102b5df02b5e00308ff0001018fff0190800305819f0001018fff000105d8ed0001018fff06e8ee0505819f0691a00502bedf07c0800514ff30e00713890001018fff000105d8ed03bb9801018fff06e8ee0501ef9f000101ef9f01efa00305f8e90d96a5070af54ee00d018334840d).1
set_option maxHeartbeats 0 in
theorem good25 : sharpCheck [([6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],6122), ([8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192)] 64 [1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1532 packed25 = true := by decide +kernel

def packed26 : SharpCert := (decodeCert 64 74 0x10587000101830184033b3c0302e1000102e102e20305dd08c0050f000155000102a90001038f0001028d0001108f0001038f15ae0704a1000119cf19d00355000104f704f80302a90ab20902dd00011dff00010ef90efa030685000114ff1580031dff248605018300039d00013483000105819f0581a00302f2e302f2e403039d37a20502ff00017b9771950108ff0004d718b4010aa1000103f1bd000117ffff00012fd7a7000102a8ff0001019df6df019df6e00302a8ff02a980031088d7000101a09fdf01a09fe0031088d71088d8030fd7a9000107dce09f07dce0a003019df6df02b6dded0302a8ff62e2b30101a09fdf01c7acc3031088d700010483fdf701dcc2ae010ff3d3bf0ff3d3c0030482969d0482969e0303f5ebe700010482969d000117f1b28d000102c8dfbddf02c8dfbde00317f1b28d17f1b28e034fd7a6f767c8d9860527ebd3bb27ebd3bc030ff3d3bf01a59a94af01019fa88081019fa88082030482969d13f5e9de0503f5ebe707f88286050483fdf707f9e9e00509fc809f0dfffe980501b0a8b701b0a8b8030fd7a9319fd1071ffffd4289800917ffff47d7a8050281ff000112b1d7000149d9a75c8b8005059bf51f9df607318304a2c2050685000101aab700010281ff03f5010281ff0282800301aab703acb80502e6a700010281ff0282800302a3c104fb9d010281ff25ccef010281ff1194ef0302a3c104a5c20501ed9d05c09f0501c29f05d3800725a101beba0d02dd28800b0f05ee093708d4010685000114ff158003288f2e960537380335000101bf01c00308cf000124df000124df24e00312df000124df000124df24e00312df37c00508ff0004d7000103dab503dab60302d9f702d9f80324df24e0031bdf000106e9df00010fffdd0fffde030195ff00014101af82014142030fffdd1080a0050195ff049e910306e9df07ffe00504a5c70788dc0110809f01d89ebf011ffffd1ffffe03410dcd86010fffdd1080a0050ca5a71ca5c80502d9f70de9a00741000106e9df0001019e9f00010ff7ff0ff88003019e9f019ea00306e9df0888800504a5c700010ff7ff20f680010ff7ff0ff880030cadc71ca5c80502dab90de9e2073ffd02a4c50504d720f2051b97000102aa9502aa9603299f000105d5e7000103abd1039cca01018fff0190800303abd103abd20302aa9505d5e805299f05ff880513d7000101d9c5000104a5c1000117ffff1880800304a5c104a5c20301d9c505ff880513d701ed9e050191bf000116efff000124e2cc8124e2cc82031ffffd1ffffe0316efff16f08003018fff000148d2ad000105a2cfff00010eddb3ff000105a2cfff14808480050ddffbff00010eddb3ff000125a2cbfd25a2cbfe0305a2cfff00016af5aff70001618aafff048ae6a8e501068080a087068080a0880301cbffdff70290998caa030eddb3ff01f184aaf5011fe9ddb3ff1fe9ddb4800305a2cfff01dfffe3f8090ddffbff21e080800707cfd1a922e7f0ea010ab0aed52582cc800917ffff60d2ae0507a49f1fa4a0073bcf028a88091d9f7dd00d6d09be0541007507be0d).1
set_option maxHeartbeats 0 in
theorem good26 : sharpCheck [([191, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],192), ([8191, 367, 257, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1532)] 64 [73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 74 packed26 = true := by decide +kernel

def packed27 : SharpCert := (decodeCert 64 3182 0x101a8a5000101a8a501a8a6032fff00010fcfff000109eaa1000109eaa109eaa20308d0a500010687b1000109eaa109eaa20308d0a500010687b10ed7d80501a8a5000109eaa109eaa2030ed7d7000109eaa1000109eaa109eaa2030ed7d718c1fa0501a8a50ffffe052fff000109eaa109eaa20310affd10affe030fcfff29eaa00d099ef7000102bdf1000102bdf102bdf2030dc28d00010ac7810ac782030ffffd1ac9d3010ffffd0ffffe0302bdf100010ac781000102b5b8ed33f79b9b010ac78102bffff0050ffffd000102ddcfff02ddd0800302bdf11d84f2070dc28d1ffffe07099ef7199ef80709f1870001199ed900011bf7d31bf7d40301a8a542bbb50101a8a501a8a6032fff00010fcfff000172dfff000104f2afdf04f2afe00302c0b08502c0b0860302d8f90380ccab010ac781000103ebf3b7000106d786a304a2eda6010287a2db3ed1dd9c01048fe3c910da8082091ffffd019ffffa09099ef7000105b6e2cf05b6e2d00302f6eef702f6eef80309f1873dd7800d7bff000129ea9f000102edcfff02edd08003148bff3df6a00502a9d31baa890101caab000107d7bac9000107d7bac907d7baca03069ffbff000124a39bff24a39c8003069ffbff069ffc800301f7ffff0001069ffbff0001069ffbff069ffc800301f7ffff0897fc800504d3a7ff05a29de40101fad7ff000107d7bac9000107d7bac907d7baca03069ffbff0001069ffbff069ffc800308c5ffff16bdb6ca0701aa81fd000108c5ffff01e8cca0c00101ad87ffff01ad8880800308c5ffff08c680800301aa81fd09f081fe057099e104c48e8f01108ffdfd19a0c5d9012c8f92f92c8f92fa037099e1118097e00501d1d7d726e1d1ac01069ffbff069ffc800309f081fd0a8683e70102c1f1b90cb1f3b80506b891c725e5ae84011ef4db21e7dbb40106cf86a327cfb6ca1707e791318fb813).1
set_option maxHeartbeats 0 in
theorem good27 : sharpCheck [] 64 [3181, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 3182 packed27 = true := by decide +kernel

def packed28 : SharpCert := (decodeCert 64 108632 0x12fff00010fcfff00017d7e030ffeff00017d000115a88315a884037d07b8cf030ffeff0ffffe052fff00010fcfff1fff800710809f168d9a012fff00010fcfff000115a8830195a30115a88315a884030ffffd15ed890115a883000101bfb9c500016febfcc300016febfcc36febfcc40310f4809f000106d5afceff0d9f99d280010190f080ff07e69fd0800518b5affd019995ace20755a7ff618cdb0315a88301d4e1ca050ffffd25a882052fff01c7ccf70110affd10affe030fcfff35a8820941000125a8810199c40125a88125a882032fff00010fcfff3bbca7016ad7f7000115aff7000111e0809f11e080a00305aadfdd05aadfde030195a0870ad7aedb0135abfc9f35abfca00310f4809f4ee0bbf3dd010190f080ff03bee8a0dd0318a080853be29ffd0515aff701c8afae0555a7ff6ad7f80515a883000165a5f300017ff09d02a1fb8b016b9ea503afeffe016b9ea56b9ea60301d4e1c904a59682090ffffd00015386bf0bf4c0d1015386bf04c5ba870307cfffdf08a386a0052fff00015386bf3e9be59c015386bf09a281a90307d0afdf08a3b6a0050fcfff01e99fda0b4135a8c4090fffdd2080a009038fdf00010da0f9000108888700012ad5fb2ad5fc03088887088888030da0f915a982050ffeff000115a9810191e3ea012ad2832ad284032ad5fb2ad5fc0315a98115a982030ffeff25a882052fff2fab010fcfff4dc78c01088887000101aacfff01aad0800355a7ff55a88003088887088888030d9ffb00012adfeb0ddbd1af012adfeb2adfec0301aacfff01d5afec0555a7ff63f5f6030888871ca1d1010d9ffb15a884057d00014081fb00014081fb5ba8cc032ad5fb000115aff702aab5ae012ad9f70001058085e50d80d2fa012ad9f705aadfde050195a0871381ec960115aff701d5a9f8072ad283000101ffec9d000102808bf102808bf20304fff5ef06ffe28e052ad5fb01b9d0bf070888870001078081e1078081e20332de8332de84030d9ffb00017ff09d000105f3000101fffbfb000140a4d1f900015eebd68500015eebd6855eebd68603019e90aa8102bda0d282073ffdff03bff08e097d018080fa0b0ffeff108291d20155a7ff0185f2b60315a8830382cfa4017d000107c080df07c080e0030ffeff25a882072fff02ef8694017d000107c080df07c080e00310aeff10affe050fcfff35a8820d10809f000103eff0ab03eff0ac03038fdf40affa0d7097000135a8814aaf9e0115aced15acee0355a7ff55a8800315a883000154e4d754e4d8036ad4ed000104b5ffdf04b5ffe00313ea83af13ea83b00315aced0afed0e80110f4809f00012fff308003058085efff00012fff01a9cec8b9012fff308003058085efff058086a0800501d5a9deff1bf3d8aaf7010190f080ff07e69fd0800718b5affd29a9b09e0555a7ff6ad4ee0515a88301bbb09f051ffffd3ce6da0514809749a89a050be7000101d4e1c901d4e1ca037d00010194e3c902bbb0f4010194e3c902e7e683033ffdff01d593cb0102d986df00012fff00012fff30800307e69fcfff07e6a080800513e680bf13e680c00305b9ffc1089386a2057d01d4e2c8071ffeff1ffffe0510809f38feed0102d986df000107e69fffff07e6a080800313e680bf13e680c00305e9ffdf08c386c005048bdf15fad00502a9d303bf95011ffeff46c9a00116b5d336b4d40501c2c3000118e0828118e08282033ffefd3ffefe0337f79737f7980307e7000114e1e70001018797ff000114e1e7019bf9e80501aad7dd0001019bf9e70001019bf9e7019bf9e80355afdd01ac8ad00146d9c50001108bdfe70001019bf4aeb7019bf4aeb80346d9c510d2b9ae0555a0a1000103a7dbb708abc3d60106b8a6cf000103a7dbb709e08288053deb000109e0828709e08288033deb3dec030dffc0ab11a7d9d00755afdd01f1a9c60755a7ff02c6d1c60715a981000165a5f300017ff691000105d38ca505d38ca6036b98b100010cf084870cf08488036b98b101cff2e30314e1e700010fd2870fd2880307acf7d70497c58a0103edf09f00010b9ae7f70b9ae7f80365a5f300013dcb000109e0828709e08288033dcb3dcc030bffd09f0c808dec057ff6910ef5ccf30109e0828709e082880307acf7d74093ecb00105d38ca510f9d284056b98b100010fd0baae9700010fd0baae973cc395a4a40305d7a69bff0001589bb5afff000147e58b8fff01a080c0c0800505d7a69bff2a8f9383a20348ffe2d36cc88197960106a0a5fed306a0a5fed40309ef99c1ab0001589bb5afff000157f4cacfff01b090808080051fffdf0001589bb5afff000157f4eacfdf01b0909fffe00503efe1c69f000129cb95ffff000103f3f7f9c5ff049dc38fc680050bfde9d8b72fcde58cd00f14e1e70dfffe980d01c080df04a597800b0ffeff0001079cf7e10001079cf7e1079cf7e20308a3869f0fbffe82052fff01918e810108a3b69f08a3b6a00327cfff028ce1c80d01afa729afa815).1
set_option maxHeartbeats 0 in
theorem good28 : sharpCheck [] 64 [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 108632 packed28 = true := by decide +kernel

def packed29 : SharpCert := (decodeCert 64 131072 0x14dadf700014dadf74dadf8030881e555afde0555a7ff55a8800315a981000165a3ef65a3f0034dadf7000132d3e9000165a3ef0001019accbb000165a3ef01fff0ac054dadf700014dadf74dadf80332d3e901e5a5d2072ad5fb000165a3ef00011ad6a9000165a3ef7ffa9a054dadf703c19f92014dadf74dadf8030881e500011ad6a900011083cd13b2eaf2011ad6a900011d9ad8af1d9ad8b0031083cd7fa8860555a0a100013deb00010dffc0ab0dfffe98054dadf700010ad4849f0ad484a0031ecdaa971ecdaa98030881e501d5a9f80b2ad2830001039ad09d0ab5e4e60165a3ef000161e1efdf61e1efe0030490809f00010788f48fff0788f490800365f1efff65f1f08003019a82870001048080c29f0001048080c29f048080c2a00316e488810001048080c29f048080c2a00316e4888156e4839b03699be7b500010496e4caa10496e4caa203699be7b5699be7b6031adbfea70001048080c29f048080c2a00316e488810001048080c29f0001048080c29f048080c2a00316e488810496e4caa2050183f7e5dd019adbede00501ee97dfff00012be0d5a0b100012be0d5a0b12be0d5a0b203028f9eefff5aefebecaa01028f9eefff498dc8c0fc03039bffbfff000164a08befcd000164a08befcd64a08befce032be0d5a0b1000102bf80b1d1c702bf80b1d1c803028f9eefff05f8f3f1cbf80101928fffffff01929080808003039bffbfff0195abffc0800914a9e3c097000102bbc0b7beb7000133bf99838d000105b78f9ef0b105b78f9ef0b20333bf99838d33bf99838e0302bbc0b7beb702eeffd0c1c60502d8d5b3c1df059495eb80980515b3918fe75ae8e8a0b20b678bf28707f08082880d0dfffe9713aa80c007018081e104fff5f0072ad5fb028ffbce0b15a98101c080e0090ffeff04a7f0f00155afdd00010ad4849f0001039ba3ff0001039ba3ff039ba480030ad4849f0defa8a0051ed5abfd29a9b09e0555a7ff01aad7de0515a98100010fafff810fafff82030ffeff36bbbd052fff03b4baa90110aeff2ceb83030fcfff00014cef854cef860304808fd30001019accbb0001059adc8f059adc900365a3ef000103a6f9b100014cef8500010fd2870001018aafff00010fd287019a828805048c95df000103a6f9b100014cef85088fd0a00904808fd300013dcb3dcc0307ffc0cb0bcadfb3013dcb00011defa6a71defa6a8033dcb08d0b1c60307ffc0cb07fffe980504808fd30bffd0a005019accbb00010ee8c6a700010ee8c6a70ee8c6a80307fffe9700010f86dfff00010ee8c6a700010188999bdf74cbe2930102dfdfffff02dfe080800302d5bfefff000102d5bfefff02d5bff0800301aac0d29f000105909fffff0590a080800302dfdfffff000106ba9cf7ff06ba9cf8800305909fffff000106ba9cf7ff2df4fec5df0105909fffff0bcabcf8800502dfdfffff07f08080800502d5bfefff7a8de4ccd90102d5bfefff0ea9a184e40301aac0d29f06dfe0c2a00703d29099bf07d290dbe0071defa6a701a688c2880507fffe9725efa4c007059adc8f1c83a0d00765a3ef09f3e8b80b3fffe500010eaffe870eaffe88030dae91000107effea100010ef8c69d00010ef8c69d0ef8c69e0307effea116e8c4c00506cdadf70ebdac9a050192d1e707dfffe00d17ffff4da8820b).1
set_option maxHeartbeats 0 in
theorem good29 : sharpCheck [] 64 [131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed29 = true := by decide +kernel

def packed30 : SharpCert := (decodeCert 64 121952 0x12fff00010fcfff00017d7e030ffeff0fff80032fff00010fcfff10ef8805099ef7000102bdf1000102bdf102bdf2030dc28d00017d7e030ffeff0fff800302bdf100013ffdff3ffe80037d7e030ffeff00017d21bc92013ffdff3ffe80037d0197bc030ffeff0ffffe0502bdf112bcf2050dc28d10808005099ef7199ef80706e1a700012fff00010fcfff000115a883000115a88315a884030ffffd000115a88305efff0115a88315a884030ffffd25a882052fff068a92010fcfff35a8820941000125a88125a882032fff00010fcfff00010881e500010dae9100010881e515aff80555a7ff5da9e60515a88300015da9e5000101b2d1e700010881e500011adc9d00011083cd069d8ee3011adc9d08dfa0dc011083cd4fc2980501a2ce9914c198f4010881e501d5afec0955a7ff028ffbce0715a88372d1ea050ffffd000133c490ff33c49180034cb7efdf000107d5abffdf07d5abffe00322d480bf6f8bf0a00506d5afdd08b5faff0355a7ff72e1c60315a8830392f8c3010ffffd25a882052fff02fabbd20110affd10affe030fcfff35a88209411ad79207099eb5000102bdf11185ba0102bdf102bdf2030dc28d000172d1e9000101b2d1e7000172d1e902a5a3d2050ffffd01c1bafd0102bdf10001059adc8f04b0bbf30103b0c3bf03b0c3c003059adc8f05f4a0e10302b7e1c107d2bdd2050dc28d0192d1e809417497e70102bdf104d9fde30102b7e1c102b7e1c2030dc2cf17d1bc05099eb5199ef80906e1a72080a00b03fff7000115a883000115aced15acee0355a7ff55a8800315a88315a884031ffffd35a88205099ef7018183aa010dc28d07cbf98601019ffcef01b3b4df03099ef716e186050ae19f148098050be701fa96013ffdff3ffe80037d7e031ffeff1fff800310809f28b8af01048bdf148c800503ec971df4ed011ffeff67dafe0117f89737f7980507e700479f28c7a013).1
set_option maxHeartbeats 0 in
theorem good30 : sharpCheck [([131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 121952 packed30 = true := by decide +kernel

def packed31 : SharpCert := (decodeCert 64 132072 0x160f3b9000109eb9f00012adfdb00012adfdb2adfdc033693dd0001018081e1018081e2033693dd3693de0309eb9f6adeda071ffeff0001019bf9e7019bf9e80355a285000155a28555a2860360f3b9000103b1ade7000107effea107effea20303b1ade703b1ade80302ced297000136fbb89f36fbb8a00302bac9e7000136fbb89f00014b91c5bf000148ebff000136fbb89f0182d5e9e00702bac9e739b682880507fffe9700014b91c5bf000101d8c6d0bf01d8c6d0c00301ddaa8fff01ddaa90800348ebff26a3d8bf0141b6809f018d90b1e00705ffffff10bac8800701b695bf07b695c00709eaa1000108bed6e100010495add7000129b683ff00010190b8b700014ac9f987000129b683ff7590b5c00706a0afc700010190b8b700014ac9f987000129b683ff000104809083bf04809083c00301ffefecc700012fff00012fff30800304809083bf00010abfff90ff0abfff9180032fff03c3a9d194012fff30800304809083bf048090b3c00501ffefecc7068080a0880749f79ff702a7b699e8012fff00012fff30800306c9f78fff06c9f7c0800520f88ebf0683f1abdc0107efffffff07f0808080032fff03ccae8aaa0107efffffff000101ccaee6d4c501ccaee6d4c603019ebee6d4c7019ebee6d4c80325efffffff42e3bfb1fa032fff07f080b0800506eaef9ebf06eaefcec0050190b8b7099dae98a60107efffffff07f080808003048090b3bf01aeacef91980129f090b3bf29f090b3c00302ebefd3b70784be95a70573fffd870493be87960b06a0afc77bb0e5880909efceb540c399cb010190b8b7000101848ffb850185a0b3be050cd484b9469a86b80902dbf9c915838dc3077d000107effea10001069ffbff069ffc800309f081fd000109f081fd09f081fe0307effea111e080a0054ed8bf0782cc84014ed8bf4ed8c00306f1a89f0fafff82071ffeff02bcfbc80b099ef70001019bf9e700010482c4b9000109e082870de2c6c2050dfffe970dfffe980301e99ed7038598c0050ed99f01a2d5f20b).1
set_option maxHeartbeats 0 in
theorem good31 : sharpCheck [] 64 [132071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 132072 packed31 = true := by decide +kernel

def packed32 : SharpCert := (decodeCert 64 195072 0x109eb9f000109eb9f09eba0031ffeff000160f3b9000109eaa1000160f3b9000109eaa16adddc057d00012adfdb00012adfdb2adfdc033693dd00013693dd3693de0309eaa1000155a28500012adfdb000114e1e7000114e1e714e1e80355a285000155a28555a286032adfdb0194e3ca073693dd1fbcc301018081e101a88da40102ced29700010a85feb70aafe8d30102bac9e71fe8e986010a85feb70cc0c8a00501abadc7000102dfdfffff02dfe08080032fff5fe394fe012fff308003018ef899ff07d9c5cd012fff6f83bd890102dfdfffff02dfe08080032fff308003018ef899ff018ef8ca800502f187f89f000107e09f90ff07e09f91800302dfdfffff000107e09f90ff000107e09f90ff07e09f91800302dfdfffff0abfff9180052fff000102dfdfffff0001359e9c908f000107e09ffffed707e09ffffed8030ad5809ffeff0e96c1d380bd0302dfdfffff37fdfc9090052fff02dfe0b08005018ef899ff000102dfdfffff08c2f2ccec012fff06efb5bbe401018ef899ff03eed8ca800702f187f89f07d292b6cb0902a3ddd09f4dfe84b0d10101cca1efc707f08082880b0bb1abff17c8c5dd0302ced2970dfffe9807018081e103ced3fa053693dd01b695c00509eaa101bfffe2097d6adeda091ffeff018addda090792c9000109eb9f4df4e701018081e1018081e2033693dd3693de0309eb9f1d88d0031ffeff0001019bf9e7019bf9e80301b695bf00010286809f028680a00301abadc700010286809f088bcdf3010286809f028680a00301abadc703b1ade80502ced297000102bac9e76fa2c3cb0102bac9e702bac9e80307fffe9701d6f1b0a20166add3ff000103b1ae888103b1ae88820301c0fba7fd000103b1ae888147cef6c501019da3eff904dbe9cff70103b1ae888104ced1f7fc0501c0fba7fd04f2a9b0800566add3ff02a7a8fbfe05029fa8fc9f0385d6d0a00505ffffff10bac8800701b695bf05b095a00709eaa10001069ffbff069ffc800313e680bf13e680c00302de85f723dff7a90106a0afc738ba9ad70116c3d2ef1ce482b80502dbf9c905b9ffc2057d01df8d85010286809f000111e0809f44b8da01069ffbff37f3e1a40104f2a9afff000103bbe8f18705d1a8a6ae0103bbe8f1870ce1b4fbf10304f2a9afff08ae92a18805018dd6f08702e9d69e810114c3d6cef72cf4e989d20109bbe9918f1dffbfe0880501dfffe3f707e080848007069ffbff0acabed80311e0809f17fffca0050286809f13e680c00505ba80bf07c080e0051ffeff01dfffe0090792c930fcea0708edd5000155a285000160f3b9000102ced29702ced2980301b695bf01b695c00339eabf01f0808007038fdf000101f38fdf01f38fe0037bff3df6a00d).1
set_option maxHeartbeats 0 in
theorem good32 : sharpCheck [] 64 [195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 195072 packed32 = true := by decide +kernel

def packed33 : SharpCert := (decodeCert 64 524288 0x155b5d700010dd700010dd70dd80355a7ff55b5d8050bbde1000115aced15acee0355a7ff55a880030bbde10bbde20309eaa1000155b5d700010dd70001159f9500014082ef4082f003159f95159f96030dd715acee0555a7ff55b5d8050bbde100014082ef4082f00315aced000155a0a10290a6c20101f9b1f501f9b1f60355a0a155a0a2034082ef000101f9b1f501f9b1f60355a0a100010bb1abff0bb1ac800301f9b1f500010181c5b1a70181c5b1a80302bac9e7000102808c93ff02808c94800301fff3fe9f01fff3fea00301d8d6c1df000102808c93ff02808c94800301b1a1c48100012fff00012fff30800302808c93ff00012fff00012fff30800302808c93ff02808cc4800501b1a1c48103b1ae8882074ed2ba9d000102808c93ff00012fff00012fff30800302808c93ff02808cc4800501b1a1c4810001019da3eff9019da3effa032fff00012fff30800302808c93ff0001019da3eff9000109a2dba18509a2dba18603019da3eff9029cbd81b0032fff0001019da3eff9079aa4c9b801019da3eff9019da3effa032fff019da49ffa0502808c93ff039db0b3fa0701b1a1c48103b1ae8882074ed2ba9d04808092a00701d8d6c1df03d8cac080070193a982f7000102808cc3ff000102808cc3ff02808cc4800301fff3fe9f0001019da3efff019da3f0800302808cc3ff0001019da3efff048badfdc7a70105d59fbbeeff05d59fbbef800321b6dc9fff44a2bce1ec03019da3efff03f2f6beb50302808cc3ff039db0b4800501fff3fe9f048080c2a00501d8d6c1df069bbfc98c0102808cc3ff1ca1f180b80101b1a1c48103b6c09081da012685ae98813ae5abdeb10302a7a8fbfd05d8d78480070193a982f706ec8086f8090183fffb8f03efffbfe8070daaddf50fe5a7de0555a0a102ced298054082ef0195a3920515aced01aad0800755a7ff6ad4ee050bbde11bfecb0309eaa16adddc071ffffd018addda09).1
set_option maxHeartbeats 0 in
theorem good33 : sharpCheck [] 64 [524287, 196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed33 = true := by decide +kernel

def packed34 : SharpCert := (decodeCert 64 524288 0x10185c6c700010185c6c70185c6c803029eddd7000103dc9fff000105fafdd705fafdd8030489ea870001018c8db7000101b888bf07d6bbd501018aafff00010dd3add70dd3add8031fd1fd00010185c6c700010b90f597000101b888bf0001018aafff03f4d3e9011fd1fd0ef8c69e0b06d0918b00010780c49f00010780c49f0780c4a00306cdffff0001018aafff00011fd1fd00010dcec49f0001018aafff00011fd1fd0ef8c69e0706d0918b15c8d7aa0b019fed95000161b900010fffa0ff000161b900010fffa0ff108082ba050197b7df000161b900010fffa0ff000161b900010fffa0ff108082ba050197b7df1197ba9a070185c6c700010fffa0ff00010fffa0ff0fffa180030197b7df00010fffa0ff0fffa180030197b7df0197b7e0030185c6c7129c9fa807029eddd7000103a4a49f03a4a4a00303dc9fff00010185c6c700010197b7df0197b7e0030185c6c70185c6c80305fafdd70780c4a0050489ea870001018c8db7000101b888bf0001029cfea700010cc8fdd70ee5fc8005018aafff0485a1b301029cfea70001029cfea7029cfea8030dd3add70ff0ac80051fd1fd00011196d8df1196d8e0030185c6c700011196d8df1196d8e0030185c6c711f7d581030b90f597000101b888bf00010cc8fdd70cc8fdd803018aafff00010dd3add70dd3add8031fd1fd0ef8c69e0b06d0918b000107bf8f830001108082b900010ce48ac11e87f5fd0107bf8f836ee5d3a701108082b924a39c80070197b7df000107bf8f830001108082b90001629fb08f000125eef89f25eef8a003629fb08f629fb0900304f7f1f7d705da91a7e80501c8c0d2b901d4bec4c40307bf8f83000125eef89f000125eef89f25eef8a00305da91a7e7068080a0880501cfffe1bd03aeeafff303108082b91ed2e78f050197b7df18d6c99e070780c49f0189a3bd8c010197b7df1eceecae010780c49f0897fc800506cdffff03b2b0dc910102dfdfffff02dfe080800302d5bfefff02b6e3a9af0102d5bfefff02d5bff08003058ac093ff0887c6f1a8050ee5fbff12f2bccb03018aafff000101a5f8efff01a5f8f080031fd1fd03bfa4a3910107bf8f83000107d08081c507d08081c603209080b727cf8fbc0506d0918b2e9fa0c811019fed9527fffeda1b018ef7df000116e8c4bf25a38e82010197b7df11e3e0940116e8c4bf17fffca005018ef7df17f7bca00502f197f3000123c2abc1000123c2abc123c2abc20373fdd2df0197bffea205029cfea71490e6ad0107dab70001068080a087068080a0880307dab714a2e18e0348b88b9d05c5dcfef401068080a087068080a0880307dab705c897d9fd01068087fabf068087fac00348b88b9d0295f3b1fd050197bffea101dfffe3f807029cfea71dd4dde7030de3bdab03868cdbbb0123c2abc1000106c8c085dd000107ffc0aaff01aec9a58c830106c8c085dd0ec880b0de0523c2abc106ec82b1a0050183fe8eb301a7c0b9f6050bffd09f1ccc8f8d0703dff08b1ec8c4a01b).1
set_option maxHeartbeats 0 in
theorem good34 : sharpCheck [] 64 [524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed34 = true := by decide +kernel

def packed35 : SharpCert := (decodeCert 64 1048448 0x144b2ef000144b2ef44b2f003058085e50acba0fb01058085e5058085e60355d8f103d6d4d40105d5ded705d5ded8032aa1a700010b90f597000102c2b8bf00010dd3add70efea7f5030fd2870001079cb7dd00010b90f597000102c2b8bf0001079cb7dd00010dd3add714efe5b6050fd28714ffb7be0907bbcba70001079cb7dd00010de2ffdf2c8f9fc00107bbcba71cbb82e60744b2ef00010b80c98300010b80c9830b80c98403079cb7dd0197e18e01129d80e1129d80e2030b90f5971cf794b30102c2b8bf4cdfe2e3010fd287000143ffbddf00013c80b1d7000101a1ffcea7000102a1ffbddf02a1ffbde0031e8382ff0001048080c29f048080c2a00302c082c0df02c082c0e00350fcfcff0001048080c29f000102dfdfffff02dfe0808003048080c29f048080c2a0030390ffbddf0791808080050f808cb5000102dfdfffff00010491deebff00010491deebff0491deec800302dfdfffff06f1beec8005058080b1db08e4d7df8a010491deebff0001118e80d3ff0001118e80d3ff118e80d480030491deebff159fdfc0800502dfdfffff00010cebb68cb700010cebb68cb70cebb68cb8031d93f59fc700010cecc8ef9700010cecc8ef970cecc8ef98031d93f59fc72a80be8ee005118e80d3ff08caa2b4a4011d93f59fc703f0b1e3bb9201118e80d3ff2ea1f5f3c8050491deebff000101d7f881c4ff01ace4cf9fdc0101d7f881c4ff01d7f881c5800339e888faff000106dfe887feff06dfe887ff80030291e08abfff0291e08ac0800301e3b88dbfff03f5989880800702dfdfffff41feeaec800b058080b1db0bf1bf9ddc07029fffdad909ffe08cb6074ffff5d103efffbfe80f07fffe9727fffeda0d05ffffff1be2fdf80d3fffe500013b80c78901c2c8ff9d0104ffb9b5000102dfdfffff00010491deebff00010491deebff0491deec800302dfdfffff06f1beec8005068080a08700010cebb68cb700010cebb68cb70cebb68cb8031d93f59fc7000101b184b8e0b701b184b8e0b8031d93f59fc742fee4cce7031dffbfe08747feeb8c880701dfffe3f70abfe0848007029cfea7000102dfdfffff0001159fdfbfff000101e080a0bfff01e080a0c08003159fdfbfff159fdfc0800302dfdfffff17ffbfc0800507e29d82a70ac1fd82a8051ca2fddd5ebffcc609018080f90884b3d00d).1
set_option maxHeartbeats 0 in
theorem good35 : sharpCheck [] 64 [1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1048448 packed35 = true := by decide +kernel

def packed36 : SharpCert := (decodeCert 64 372872 0x10da0f93fbebe0132de83000132de8332de84030da0f93ffefe050ffeff0195c8fa01018081e1018081e2033ffefd4b86fa030ffeff0fff800302bdf11cd2df010da0f900012aa1a7000155d8f100012aa1a77ffa9a05018081e1000103d5d2e501858487012aa1a7000102c2b8bf00010fd28702d28ac80504cfbad7000102c2b8bf00010fd287000102c2b8bf048e8fba010fd28702d28ac80504cfbad707a1c5a00705b0cfb100010de2ffdf0de2ffe00304cfbad700010de2ffdf00010de2ffdf0de2ffe00304cfbad712b2bab80505b0cfb10a808a8a0503fff48d0dfffe9807018081e104fff5f00732de83000104ffb9b504ffb9b60314cfb8df14cfb8e0030ae3a3a50bb1daaa030da0f901eaa288090ffeff4cd3980101cfffdf01cfffe00302bdf132d6eb070dc28d00012aa1a72aa1a8033fffe5000172dfff04b7fbd80101b2dfe501b2dfe6030d9ffb000105c4b2e10294cc8d0155dee502b4dcec012aa1a700010b90f597000102c2b8bf00010dd3add70dd3add8030fd28700010b90f597000102c2b8bf00012c9beea700010dd3add739ef9c80050fd2870de2ffe007029099d747938201029099d7029099d80305abb1cf00010de2ffdf00014a818d870001048080929f04808092a00303b680d1df03b680d1e00339feee870183fffb900507bbcba728d4e0fe0506c4b2ef1be2fdf80d01bfffe10884b2d2097d000ffeff000129feefff000102dfdfffff00010491deebff0192cab3b00102dfdfffff06f1beec800501888092bf000102dfdfffff02dfe080800301888092bf01888092c00304f8808dc7000127d49fdec70dc9c399d30106cdd694ff4aa0bf91b3012ea1f5f3c72ea1f5f3c8030cf1bf8c873b93b4ffd00701dfffe3f70abfe0848009029cfea7000102dfdfffff00010adfb580ff07f99be3990102dfdfffff0dbf9581800510fffd04a982d5a90102dfdfffff00013593b4dfc73593b4dfc80310fffd02dff0fffe0507e28c82a90bcdd3a4b0071db2fdd749ceec80070fffff01f985a10d0792c96bbaed0101e792a901e792aa03028cad36bef20d).1
set_option maxHeartbeats 0 in
theorem good36 : sharpCheck [([1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1048448)] 64 [372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 372872 packed36 = true := by decide +kernel

def packed37 : SharpCert := (decodeCert 64 524288 0x172dfff000101b2dfe501b2dfe6030d9ffb000101d4c28900010180808d000103f8aced4baead0101d4c28903d49eeb010180808d06e3afec0701bfffe10494c1fa077d000101d4c7fd00017ffa99000103abbde701c4eab40103abbde703abbde80301d4c7fd04a19fde01058085e5058085e6037ffa9906808080073fffe5000104f2a9afff0001019da3a49f019da3a4a00304f2a9afff04f2a9b0800301d7ce8fff000104f2a9afff079cacbed20104f2a9afff04f2a9b0800301d7ce8fff06c9f7c0800501b488c09f07fe8080a0073fffe502affbc5034081fb000106cdffff04c6e3d80101aa81fd0389d8f40101aa81fd01aa81fe0307effea1000171e5a7ff000114a399c50001018688c1c5018688c1c603108082b9000102ffcff300016bf39fff0001118d8087000110d6cfff10d6d080036bf39fff0001118d80877d80a088050283e1f100017fffeffb12979ba001018dd6f087018dd6f088030283e1f1018283d1ee0547f3be8500017fffeffb000104f2a9afff04f2a9b08003018dd6f087018dd6f0880349f79ff701c9f78ff40571e5a7ff000104f2a9afff04f2a9b080037cc9f0830198a2b6ac0105eef3a08305eef3a08403118d808303f7fea6ac01068080a087068080a0880301bbdcc7f703a3a48caf0724a39bff02dfffd3f40f0897fbff000104f2a9afff04f2a9b0800302f5eecfff02f5eed080030fe8809f01ae88c0a00b02808bf1000104f2a9afff04f2a9b0800301d696d5dd000104f2a9afff00010feffc83ff059ad4c4940107efffffff17dffc84800504f2a9afff0bb795eaf50301d696d5dd06c8c085de0501b7baa1000104f2a9afff02c49ecbd00104f2a9afff04f2a9b0800301d7ce8fff06c9f7c0800501b088cc9103afe9fec60704fff5ef16e882820b3ffefd0494c2f80b0ffeff000107effea107effea20305ffffff000104f2a9afff04f2a9b0800301d696d5dd000104f2a9afff000107efffffff07f08080800304f2a9afff04f2a9b0800301d696d5dd06c8c085de0501b7baa1000104f2a9afff1995dcad0104f2a9afff04f2a9b0800301d7ce8fff06c9f7c0800501b488c09f038bd6d0a00701cfffdf07cfffe0052fff000107d0afdf07d0afe0030fcfff019ffffa0d).1
set_option maxHeartbeats 0 in
theorem good37 : sharpCheck [] 64 [524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed37 = true := by decide +kernel

def packed38 : SharpCert := (decodeCert 64 1048574 0x12aa1a72aa1a80360ef9f00011f92c100012aa1a700012aa1a72aa1a80360ef9f00011f92c101aaa38a072ad5fb000155afdd00012ad9f72ad9f80355a0a100012ad9f7000105f300012ad9f72adfec0555a0a17ffa9a0555afdd01aad080050bbfc1018284b10155a0a155a0a20355afdd55afde030bbfc10bbfc2031f92c100010180808d0180808e0355afdd00012adfeb000102fff3ff02909bcc012adfeb03aad3ec0555a0a101a3f5e00102fff3ff00010de2ffdf0de2ffe0030cfffe890cfffe8a032adfeb00010cc8fdd700010cc8fdd70cc8fdd803019a82870001029c82b30001029c82b3029c82b4030cc8fdd700010cc8fdd70cc8fdd803019a82870fff8294070a808a890001769cfbaf0001039bffefff0001039bffefff039bfff080032ab69d92a72dd29d82a80517e389e9018e80859a0503aad3eb1b8dddd60955a0a1088eccc70755afdd01d5afec070bbfc171d5bd0155afdd0487f99a010bbfc160efa0051f92c1018081e2072ad5fb01aad7de090888870001018081e1018081e2032ad5fb1c8fdb0155afdd2a9bead50104ffb9b5000102e9ffe88700012fff000103968087ff00012fff00012fff30800303968087ff039680b8800502e9ffe887068080a088076bffe6ef0001039680b7ff000103bbe8f18703bbe8f18803039680b7ff039680b8800302e9ffe887000103bbe8f18700010ad4c0cfff0ad4c0d0800314c3d6cef700011f98979ef71f98979ef80303bbe8f18717ffbfc08005039680b7ff0001039bffefff1fd7d3f4d901039bffefff09b7dd9287030ad4c0cfff01bcfbaa96fa017ce080bfff7ce080c08003039bffefff6ec2b7f2ca010ad4c0cfff14b9fd8eb6051b95bff7ff298680b8800702e9ffe88709bbe99190076bffe6ef06ec8086f80773fffd8704c9ffcc80071daadbfd3cfac9890501aacfff02b1c8cb032ad28305b1c38f0114aa82a114aa82a2032ad5fb01aad7de0708888732de84050d9ffb01bfffe20b).1
set_option maxHeartbeats 0 in
theorem good38 : sharpCheck [] 64 [1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1048574 packed38 = true := by decide +kernel

def packed39 : SharpCert := (decodeCert 64 524288 0x149e8bd49e8be030888870001088887088888030d9ffb000149e8bd000149e8bd49e8be0308888714d4ad0155a7ff55a88003088887088888030d9ffb5f90c2077d00011f92c1000120efb900011f92c14081fc052ad5fb000115aff715aff8030bbfc100011f92c1029aa90115aff715aff8030bbfc1000155afdd55afde030bbfc10bbfc2031f92c12ad284052ad5fb55a88007088887000155afdd55afde032ad28303a0d0ca0155a0a155a0a20355afdd018fdb96032ad2832ad284032ad5fb55a880050888870cf6f6030d9ffb007d5f91c00b0ffeff05c0a20115a88301a9b1890155a0a155a0a20355afdd55afde0355a7ff55a8800315a88315a884037d00012ad5fb000155a0a1018fea950105aadfdd05aadfde0355a0a155a0a20355afdd01aad080052ad283000105ffffff068080800355afdd0dc9f6c70105aadfdd00010197bffea1000105d49bc7df0001019da3a49f000105d49bc7df058e8182db01019da3a49f06f1beec800501888092bf03d3c989b801019da3a49f000122d4808fff22d48090800301888092bf02a5a3b6e00506d7fff1bf0ed1bef08009029cfea70001039bffefff0001039bffefff039bfff080032ab69d92a72dd29d82a8051b8dddd501b4eadaa00701aacfff06d5afde052ad283018081e2052ad5fb55a8800515a8830001018081e100010185c6c700010185c6c70185c6c8030de2ffdf00012acdbbdf00012acdbbdf2acdbbe0030185c6c745a9fadf010185c6c70185c6c8030de2ffdf39b68288070dfffe971ce8c4c007018081e1049c8380032ad5fb000104ffb9b504ffb9b603029cfea7000108b8fdb7000104ffb9b5000104ffb9b504ffb9b603029cfea70001029cfea7029cfea80308b8fdb70fd5b5960714d4d89d1faad3fe0715a88301bfffe2077d3ffefe070ffeff25a882072fff00017d00013ffdff0001018081e100010185c6c700010185c6c70185c6c8030de2ffdf000134dffb8734dffb880340b7b9df40b7b9e0030185c6c7000103da91c9ff03da91ca800303e196f9bf03e196f9c0030185c6c71aa58285030de2ffdf13eed8c5050dfffe971ce8c4c007018081e101b3c3be033ffdff01bfffe2057d3ffefe0510aeff10affe050fcfff35a8820d).1
set_option maxHeartbeats 0 in
theorem good39 : sharpCheck [([1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1048574)] 64 [524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed39 = true := by decide +kernel

def packed40 : SharpCert := (decodeCert 64 210944 0x10da0f900010888870001088887088888030da0f915a982050ffeff000115a98115a982030ffeff0fff80032fff00010fcfff0004bbdf0194b583017d0001018081e100010ee8c6a70ee8c6a80307fffe975be781bd0116e8c4bf16e8c4c00305ffffff18ffb5b905018081e1029888cb033ffefd01c080e0051ffeff1ffffe0504bbdf0ea6900302d6e9000132de8332de84030da0f90da0fa030ffeff0001018081e1018081e2033ffefd3ffefe030ffeff0fff80032fff0001018081e1018081e2033ffefd3ffefe0310aeff10af80030fcfff000792c92791ca09028cad0006e1a7000149e8bd000155a0a155a0a20355afdd55afde030bbfc1489fda0155a0a155a0a20355afdd55afde030bbfc10bbfc20349e8bd55a880050888870001079fed95079fed960355afdd000106caccf3000102e9ffe88702e9ffe888036c8291970001039680b7ff039680b8800302e9ffe88710bb95c2e101039bffefff01d6c489e7b701039bffefff08c6838fdb0322d4808fff25f080808005068080a08706f5e59fe7036c82919704e596cfbf0573fdd2df01dfffe3f8051daadbfd36fd81b30301aacfff07f59cf40555a7ff01aad7de050888870daae6031d9ff9000101aad7dd000108b8fdb70001029cfea70001029cfea7029cfea80308b8fdb70ad5fbe0050c8a93a916aea99c0101dfffe3f701dfffe3f8030ad5fbdf0001019da3a49f0001019da3a49f019da3a4a00307ead5ffdf0987f9a480050c8a93a916e08f8a0508cac4f31d8dd5d60725a88101cfffe0052fff000101d0afdf01d0afe0030fcfff00410001029eddd7000103dc9fff000105fafdd705fafdd8030489ea870001018c8db7000101b888bf16b1ca01018aafff078ed8f0011fd1fd00010b90f597000101b888bf0001018aafff00011fd1fd0df2ffd60908fef681000117f7bc9f17f7bca00302f197f309f0fff801029cfea719b486840107dab70001068080a087068080a0880307dab719c896d40301dff889bf01dfffe3f805029cfea7029cfea8030de3bdab0485ebb18e010297fbd3f30297fbd3f4030bffd09f1c808bf40703dff0cd1dc2fe9a150fffdd018f90e00f038fdf40affa13).1
set_option maxHeartbeats 0 in
theorem good40 : sharpCheck [([524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288), ([372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],372872), ([524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288), ([524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288)] 64 [210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 210944 packed40 = true := by decide +kernel

def packed41 : SharpCert := (decodeCert 64 524288 0x10ed3cf00010ed3cf0ed3d00344b2ef00010ed3cf00010ed3cf0ed3d00344b2ef5386c00505d5ded70001069ffbff4dbba8fb01069ffbff069ffc800311e0809f17fffca00505d5ded713a8a2ac0315bfbf000117bbc9af000127fbb4a7000127fbb4a727fbb4a80301bae7ae9701e2e2e2c0052598b5df2d97b5e00317bbc9af1bd2f2bd0344b2ef000129e7ce9f29e7cea0030dd8b8d700010dd8b8d70dd8b8d80307bffacd01def0bcba011598b3a51598b3a603108082b9000127fbb4a7000127fbb4a727fbb4a80321ffdff700016effffff00010190ffdff70190ffdff80329e7ce9f00013c80b08b00015884bbd30001058080b08b0001058080b08b058080b08c035884bbd305d884ebe00527fbb4a7000104c3ffffff000104c3ffffff04c480808003019484ebdf000103b6a9bea5000105efe2f9b900010199ccea97000131e3bbde8731e3bbde88030199ccea9707e7dfc8d10303b6a9bea50ba8cfbdd60103b6a9bea503b6a9bea60305efe2f9b90abfd9a1f80705d884ebdf0efe91a3c00727fbb4a7068080a0880721ffdff70001068080a087000109a68cb7df5e93c4b8ae01068080a0870fa68cd7e80521ffdff706a2808080056effffff000109a69d97deff09a69d97df800304c3efa084874f9ecb9786a3010384bffffcb707c8afa080c0052699f3c7df2699f3c7e00310b78cb7df16edd1daa00329e7ce9f02f6e7cea00d1598b3a5000108d3869bfd08d3869bfe0353869bff53869c800307d08081c507d08081c603108082b90287fb98a00d17fffc9f3d98b2800905eb9e971deb9ab80714e1e7000103ffffef000119dffeb100011ddffea11ddffea203078df7bf000119dffeb10001078df7bf20edf5f20502c2b8bf000119dffeb109b5e29a0109d0afff23b0aeb2050fd287000118c09bc5000103ffffef05e0af810119dffeb100012bbffff900010f808cb5000128bff5a700011ddffea10180dffffa09078df7bf1ca99baf0103ccbfbfad03ccbfbfae0320edf5f120edf5f20302c2b8bf00010297ebc49f0297ebc4a0030fd2874beed7b90d07acf7d7000149fb949f00016effffff0001079bb58b000101c096c9ab01c096c9ac0330a4ccd156ffe7df0103cdd8e7000105d884ebdf05d884ebe00301f488eee501f488eee6032b9f9f99029fa88e800d0ed3cf01a084b8011cc09bb5000102dfdfffff000107dff9a1f707dff9a1f80302dfdfffff02dfe080800305d884ebdf08b7e4ebe00501f4bb95ed06b5c7cfa5032afbcbe153f3cec00544b2ef000101adf5f2870001019484ebdf01b2c5acb90149fb949f000143c2c3bd00012bbdbcc101b8c5d980011effe6970001028080e2ff0001028080e2ff028080e3800305afff839707afffe6980548809a8704e1f5f2a80f05ffffff35bffec21301dfffdf08b386a00d).1
set_option maxHeartbeats 0 in
theorem good41 : sharpCheck [] 64 [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed41 = true := by decide +kernel

def packed42 : SharpCert := (decodeCert 64 372872 0x102bdf1000114e1e714e1e80301cfffdf01cfffe00302bdf102bdf2036dcd000101858fed01858fee036dcd6dce030cd4bf00013fffe500017ffffb000115bfbf000114e1e7000115bfbf538acb0114e1e72aa1a80501bfffe101eaa18a070ffffd000114e1e701bbdfc70114e1e701838bec0301cfffdf01e4e1c80502bdf1000115bfbf000114e1e700015386bf5386c00305d5ded7000115bfbf0001019fed95019fed960305eb9e9705eb9e980314e1e706808080073fffe5000106bea4d70001078b8bad078b8bae0314e1e700014ce6d500014ce6d54ce6d60306bea4d7000104cfbad700011ae7cadf000133fdd29f000133fdd29f33fdd2a0031ae7cadf4ee59d80053598b3e74ffffec80504cfbad705ae83c5030290d6a900011ae7cadf000102a7deafff02a7deb0800301d8a2929f000102a7deafff000102a7deafff02a7deb0800301d8a2929f048080c2a005039fffc19f04f8a1d3c0051ae7cadf1ae7cae0033598b3e74ffffec80504cfbad7000107f4cfbcdf07f4cfbce0030290d6a907dfd3c105078b8bad0deb9cb00714e1e7079fed96073fffe5079386a6070192bdeb01fcdefa096dcd02db8fbb014dade34dade4030185fdbb01a7e38c030cd4bf01dfffe00d41000114e1e7000114e1e714e1e80301cfffdf01e4e1c80502bdf1000115bfbf000114e1e7000115bfbf000114e1e72aa1a80501d2bdd101fcdefa076dcd01adc8014dade34dade4030185fdbb0185fdbc030cd4bf004152a1a5090792870586d58e0101cfffdf01cfffe00302bdf1000106dc81a706dc81a80302d4c2970001169f9cff169f9d800309e0828709e082880304cfbad70001169f9cff169f9d800309e0828700013080d6c9000101fff4928f01fff492900372a8eddf000102808cb08f02808cb0900301fff4928f01fff492900372a8eddf01e0d8c2ca0302ddd7b2ff03d080a0e0051fff9f874ffff5d20504cfbad70eafbce00509b0c3bf0dfffe980501d2bdd104a6ffea0514d4d71db3bc05028cad199ef80d).1
set_option maxHeartbeats 0 in
theorem good42 : sharpCheck [([524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288)] 64 [372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 372872 packed42 = true := by decide +kernel

def packed43 : SharpCert := (decodeCert 64 407222 0x112bac7000107afd7000119ea9f19eaa0032fff00011a9a9f1a9aa0030fcfff00017695d97695da0309eaa1258be30101b695bf00010180808d000105efff000105efff05f0800301ced28915efab0101ced28901ced28a030180808d02d4c2980701b695bf02b695ce0509eaa101bfffe20508d0a503c2dbb40101bfffe101bfffe20308d0a510ccfb0307afd70af5f90103b1ade703b1ade80302ced297000102bac9e702bac9e80307fffe970fbce7a50102bac9e72de9a69d0107fffe970abac8800503b1ade742fcd58bfc010febb1ae870febb1ae880302ced2970dfffe980701b695bf06b7869c0509eaa107de8b87010ffffd47f2ab052fff4fb3cb0102ced297000102bac9e702bac9e80307fffe97000104f2a9afff04f2a9b0800302aeb6d1ff02aeb6d280034ce5b69f4ce5b6a00302bac9e73bf7b3fc0172a8eddf0001048080c29f048080c2a00372a8eddf04dabccdbe0366add3ff000103b1ae888103b1ae8882034ed2ba9d000103b1ae88810001019da3eff90bf9d785e49b0108edd5ffffff08edd6808080030ff6c1dc908513f7b0f9cbd903019da3eff903b69891ba0303b1ae888104ced1f7fc054ed2ba9d048080c2a00572a8eddf000103b1ae88810bc3c2d39801019da3eff919a490dca00103b1ae888104ced1f7fc054ed2ba9d04ecd1b28c810103d2d6f480ff08dc9393f6860103c984c083ff20e69eb3e8f6010a8fb1c3fcff0dd8b684818005029fa8fbfeff05f1fff0808005048080c29f04d9faa1f30372a8eddf04f2a9b0800766add3ff02a7a8fbfe070297a8fe8703efffbfe80707fffe970c8990ab0505ffffff0dfffe980501b695bf0484e7d80509eaa102f9c3910110affd3cebf4050fcfff29eaa00b41000112bac706d3fd0107afd7000102ced297000102bac9e702bac9e8030bb1abff6ec9bcb7fa0102ced2970dfffe980501b695bf0484e7d80519ea9f33a2e3032fff000102bac9e702bac9e8030dfffe970dfffe980301b695bf0396a9ac031a9a9f29f4e7030fcfff00010290e4ff000110d487000102d4c2970001019a8287019a82880307fffe9707fffe9803018a84df0001018a84df018a84e0030290e4ff000107fffe9707fffe9803039ae9df039ae9e00310d4870001078df8a3078df8a40302d289e302d289e40307fffe9707fffe980303abbde70b82b9b70302d4c29706808080093fffe505ff89cf01019ffff906d5fb800b4129eae20b07928730fcea0d).1
set_option maxHeartbeats 0 in
theorem good43 : sharpCheck [] 64 [407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 407222 packed43 = true := by decide +kernel

def packed44 : SharpCert := (decodeCert 64 1048574 0x114e1e7000115bfbf000114e1e72aa1a80555a28500010bcd992689e70149e8bd000155a285000155a28555a286030dd700012adfeb2adfec0355a0a100012adfeb00012adfeb03a3cfa20355a0a10180808e0555a28500012adfeb2adfec0355a0a100012adfeb11d3ae94012adfeb01d5c99d0355a0a10180808e0555a28501aac2a8050dd701aad080070bbfc103ebe6e20155a0a155a0a20355afdd7fd2a7030bbfc10bbfc20349e8bd01aad7de090bbde1000155dee500012aa1a700017ff09d000155dee500012aa1a701fff0ac0701aad7dd000101ced28901ced28a030180808d000103b18e93000108809deb08809dec0303b18e9306df86920301ced289000102efb8bf02efb8c00302bac9e7000102efb8bf3fd08f900102efb8bf02efb8c00302bac9e705aa82a8050cfffe890fbac7f2050180808d05ffe0ac0755afdd000102bb87d3000102bb87d302bb87d4030293caa3028de0e701099da3ef00010caddfb500012b92a7c100010cebf8e7000124fff987000137c086f700010cebf8e769abf8e8070ad4849f000121ffdff7000133affeff55afdef80516d087f7000124fff98700013bd080ff3bd08180030caddfb5000137fea0a900013c80b08b00015884bbd300012fff308003058080808b058080808c035884bbd3028cae80f90327fbb4a700012fff30800304c3ffcfff00012fff30800304c3ffcfff04c3ffd08003019484ebdf00012fff00012fff30800305d884bbdf05d884ebe00527fbb4a705fffff0880721ffdff700012fff018b82ecc8012fff30800305fffff087068080a0880521ffdff703c6eae1e7034a8086f70001058080b08b0001058080b08b058080b08c037fffeffb09d8d29ca5016bffe6ef06ec8086f80724fff98700012fff1ebfae96fa012fff3080030790ffcfff07918080800544abffdf0391abffe00f0ad4849f018ad085800b1080bbf300010abfb68cdb0abfb68cdc032fff00010abfb68cdb0abfb68cdc032fff3080031fcabf00010abfff90ff0abfff9180032fff05c7bb84fe012fff3080031fcabf1ffac00505d7e4f19f1e97dd80a4010297fbd49307f080bff4090bb0ee936ab1ae880d03a481f5118ff7de0955a7ff02b0eac6070bbde102b695ce0909eaa101d4e1ca0d).1
set_option maxHeartbeats 0 in
theorem good44 : sharpCheck [] 64 [1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1048574 packed44 = true := by decide +kernel

def packed45 : SharpCert := (decodeCert 64 524288 0x10bcd99000149e8bd00010dd7000115a29f000115a29f15a2a0030dd715aff8050bbfc1000149e8bd55b5d8070bbde100016ad7f7000115aff7000155a0a155a0a2033fffe5000101f9b1f501f9b1f60355a0a155a0a2033fffe543b1bd0315aff755afde0555a7ff6ad7f8050bbde17695da0509eaa10008d0a5000155a0a155a0a20355afdd55afde0355a7ff55a8800315a88302a1b4fb0115a8835aa6fc0308d0a51df8aa0507afd7000114e1e714e1e80355a285000155b5d7000155a28555a286030dd7000155a0a1000105aadfdd05aadfde0355a0a155a0a20355a285000117fffc9f17fffca00305aadfdd05aadfde0355a0a101b2c8fdf40102d5a1e4df02d5a1e4e003018089d8df018089d8e0031ad482a73db0c7a2030dfffe971383d5e40355a28501e3f2bc050dd701aad0800755a7ff55b5d8050bbde1000101aad7dd000102efb8bf02efb8c0030abac7ff0abac8800303b1ade700010ad5fbdf0ad5fbe0030daa80bf74de91ca0103b1ade710dbaea80503f9a9f507f79cff050bbde101b695c00509eaa1000114e1e70001059cc5d72392bd0114e1e705b1a7c00555a28502fdefa30155a28555a2860355b5d7000173fffd8773fffd8803069ffbff000127fbb4a7000127fbb4a727fbb4a8036bffe6ef25c7e9bd0173fffd870287fb98a007069ffbff0d8bdaa50304b5ffdf000173fffd87000127fbb4a723e9b1930127fbb4a742f4a0fe0365bfe393000127fbb4a70184dacda70127fbb4a727fbb4a80365bfe393018dbb97bc0506c083db000102ea80939702ea8093980365bfe3930001068080a087068080a0880365bfe39365bfe3940306c083db6bffe6f00573fffd870287fb98a009069ffbff00010193fb9b9778e08583017a9ff987028e9b94a00504b5ffdf7ed5f8e80714d4d89d1faad3fe0715a88301d4e1ca090ffffd01cfffe00b2fff000160f3b9000101b695bf01b695c00309eaa1000114e1e70ff7d00114e1e714e1e80355a28502f191f20155a28555a286036adddb01d4e1ca0710affd01b9f9c00702fbbf01bddbba014dade34dade4030881f9000155a0a1000107fffe9707fffe980305aadfdd05aadfde0355a0a101a3f6ca034dade3000105aadfdd00010197bffea10197bffea2031daadbfd1daadbfe0301a2ce8506cdade4050881f901aad0800755a7ff5da9fa0515a88300014dade300010ee8c6a70ee8c6a8030dfffe971280f28f034dade3018ab9c60372d1fd01bfffe20513abbd75bff0050cd4bf0197a6a513).1
set_option maxHeartbeats 0 in
theorem good45 : sharpCheck [([1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1048574)] 64 [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed45 = true := by decide +kernel

def packed46 : SharpCert := (decodeCert 64 262112 0x112bac7000107afd700010bbde1000119ea9f25a882052fff11f4bc0102fbbf00010cd4bf00010dd70dd8030bbfc1000149e8bd55a880050bbde100010bbde10bbde20309eaa1000149e8bd00010dd700010dd70dd8030bbfc1000149e8bd55b5d8070bbde100010bbde10bbde20309eaa15f90c20708d0a5000115a883000115a88315a8840308d0a51df8aa0507afd700010dd700010dd70dd80355a7ff55b5d8050bbde100010bbde10bbde20309eaa1000155b5d700010dd700010dd70dd80355a7ff55b5d8050bbde1000155a0a1000101f9b1f5000104d19afd000104d19afd04d19afe0301f9b1f506caccf40555a0a102ced2980555afdd01aad0800555a7ff6f92ff030bbde10bbde20309eaa16adddc070ffffd619eae072fff000109eaa1000160f3b9000109eaa16adddc0510affd2d88ab0502fbbf000115a88300010881f90881fa0355a7ff55a8800315a88315a8840313abbd28d3c2050cd4bf35a8820f4100010bbde100010bbde10bbde20312bac700011df8a91df8aa0307afd700010dd70dd80355a7ff55a880030bbde100010bbde10bbde20319ea9f28a1bb052fff00011a9a9f1a9aa00302fbbf000128d3c128d3c2030cd4bf004135a8c40f04bb9d000129ea9f000109eaa101ae99b50109eaa151d8e7031ffffd29eaa00541000129ea9f000114e1e77a9d890114e1e772d9c50301dfffdf01f4e1c8054129eae20504bb9d2ea6800702d6e900028cad0006e1a739eac015).1
set_option maxHeartbeats 0 in
theorem good46 : sharpCheck [([372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],372872), ([407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],407222), ([524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288)] 64 [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 262112 packed46 = true := by decide +kernel

def packed47 : SharpCert := (decodeCert 64 372872 0x102bdf1000102bdf102bdf2036dcd00010cd4bf00017d7e030ffeff23aec3017d7e030ffeff0fff800302bdf10001018081e1018081e2033ffdff3ffe80037d2899a0030ffeff028ec2017d00013ffdff0001018081e1000114e1e7000114e1e714e1e803018081e10194e3ca053ffdff01bfffe2057d3ffefe050ffeff0ffffe0502bdf112bcf2056dcd07b2a9017d7e0312bcf100017d00013ffdff000132d3fd00014dade34dade40332d3fd32d3fe033ffdff72d1fe057d3ffefe0512bcf112bdf0056dcd13aac0050cd4bf1fff80090792c9000102bdf132b1c6010ffeff0fff800302bdf102bdf2030dc28d00017d00013ffdff00010180808d0180808e03018081e1018081e2033ffdff60f2a0037d3ffefe050ffeff7fbffe017d6093cd013ffdff0681c1f90101bfffe101bfffe2037d3ffefe050ffeff0ffffe0502bdf100010180808d00010180808d0180808e0301bfffe102bffff0057d00013fffe500014081fb000102d4c29702d4c298033fffe503bdf6ee013fffe53fffe6034081fb018081e2053ffdff000106dc81a706dc81a80301d4c289000108b0c3b108b0c3b20305f3000108b0c9a508b0c9a6037ffa99000109e0828709e082880304cfbad706e78dc00109e0828700015ffd89b5029dd0cf014ffff5d10295aedbff0504cfbad70eafbce00509b0c3bf0dfffe980501bfffe10494c1fa097d01c080e0090ffeff0001019bf9e7019bf9e80301bfffe100016ea1dcef6ea1dcf00301dca9a38f000102a7cdb08102a7cdb082036ea1dcef000102a7cdb081000102a7cdb08102a7cdb082036ea1dcef0395ef8cf20501dca9a38f02cacb80800501f396d39b000102a7cdb081000102a7cdb08102a7cdb0820302cacaffff000110cffd00012fff30800310cffd10cffe0302a7cdb08100012fff30800310cffd00012fff00012fff30800310cffd10fffe0502a7cdb08102a7de80800502cacaffff04f2a980800701f396d39b06e5af839e070199fffce504e9bff392077d000101dca9a38f01dca9a3900301f396d39b000102a7deafff02a7deb0800302cacaffff02cacb80800301f396d39b01f396d39c030199fffde30392cab4f0050ffeff01e9a0e90702bdf15299e7070dc28d1ffffe090792c91792ca07028cad199ef80b).1
set_option maxHeartbeats 0 in
theorem good47 : sharpCheck [] 64 [372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 372872 packed47 = true := by decide +kernel

def packed48 : SharpCert := (decodeCert 64 131072 0x107afd7000109eb9f09eba0030ffeff0fff80032fff000102fbbf00010cd4bf000109eaa1000109eaa109eaa2037d000109eaa100010bbde1000109eaa115a884057d09eba00508cfa700017d7e0308cfa708cfa80307afd7000109eaa1000109eaa109eaa2037d00010bbde1000109eaa100010bbde100010bbde10bbde20309eaa115a884057d15a982070ffeff19eaa0072fff00017d000109eaa109eaa2037d01f3e10310aeff10affe0502fbbf12d7ca017d7e0313aabf13aac0030cd4bf29eaa00f04bbdf00017d000109eaa1000109eaa109eaa2037d09eba0051ffeff1ffffe0504bbdf04bbe00302d6e900012fff00010fcfff00017d000109eaa1000109eaa109eaa2037d09eba00508cfa7000107afd7000109eaa109eaa2037d000109eaa10daf960109eaa109eaa2037d09eba0050ffeff0ffffe052fff000109eaa109eaa2037d000109eaa10293d70109eaa109eaa2037d09eba00510aeff10affe050fcfff1ffffe0b0792c91792ca07028cad0006e1a700038fdf00709700010bbde1000129ea9f000792c9000129ea9f00014082ef4082f0037692cf000103b1ade703b1ade80302ced297000102bac9e702bac9e80307fffe970d9e86990102bac9e73fdfbed80107fffe970abac8800503b1ade71c8efea2f00102ced2970dfffe98074082ef000166add3ff66add4800327a99c87000166add3ff000102808cc3ff02808cc4800301b1a1c48101b1a1c4820301c0fba7fd01c0fba7fe0366add3ff02a1d6a7c90327a99c87018dd6f0880501dfffe3f70287a98080051ebfff8f1ebfff90037692cf05a3f5e90709eaa106dcf0ff011ffffd019ffcf0070792c930fcea05028cad00014082ef000114e1e714e1e8034082ef4082f0030192bae101d2bdd2050dc28d000114e1e7000114e1e714e1e8034082ef000114e1e700015386bf5386c00305eb9e9704eb8c8a0105eb9e9705eb9e980314e1e706808080054082ef54e4d805019ffcef01f4e1c8070792c90487e7fd014082ef000118a0838f18a083900301a78fb901e792aa05028cad16e1860709f18700014082ef04cd87dd014082ef4082f0036ad4ed000108b8fdb70001029cfea7029cfea80308b8fdb708b8fdb80307ba9d9300010ad5fbdf0001019da3a49f019da3a4a003068080a087068080a0880301dfffe3f703d1f88fae030ad5fbdf0ad5fbe00307ba9d93129098f4050d9abb891d8dd5d60748b88101f38fe007709749a89a0d0be7005eef000115a98115a982031ffeff000115a8833689d90115a88315a884037d02f1e3012ad2831c8bf70155a0a155a0a20355afdd55afde032ad2832ad284032ad5fb55a8800515a8833ceb9d012ad5fb000155afdd05fbbee10155a0a1000128d480bf28d480c00355afdd01aad080052ad28304f8d5a0012ad5fb01aad7de0715a8833ffe80057d15a982051ffeff35a88207099ef700013ffefd3ffefe0312bcf105a6df990112bcf124afab030dc28d6fa7fe0101dfffdf01dfffe003099ef7299df80706e1a7000155afdd04f7ccaa0155a0a1000128d480bf28d480c00355afdd01aad0800555a7ff01aad7de0545a8a145a8a20304eacf34e9f009019c8b000115a98115a982031ffeff000155afdd55afde0355a7ff55a8800315a883000114e1e714e1e80301aad7dd0001019bf9e7019bf9e80355afdd000146d9c5000146d9c546d9c60355a0a103f4a8d70146d9c509e5eb960155a0a1019bf9e80555afdd01f1a9c60755a7ff01aad7de0515a88301bfffe2057d0001018081e1000114e1e7000114e1e714e1e803018081e10194e3ca052ad5fb000155a0a1000107fffe97000109e0828709e082880307fffe9707fffe980305aadfdd0daaddf60555a0a1029bf1bf0355afdd01aad080052ad283000105aa82a705aa82a80307fffe9707fffe980305ffffff07ffd09e0355afdd000108ebfe9108ebfe92030ad4849f0ad484a003069ffbff06a8ff9e01069ffbff069ffc800311e0809f63a5dbcf0106d5afdd1f988f91072ad283018081e2052ad5fb57f6e20515a883000114e1e701878bff0114e1e768b08e03018081e10001079cf7e1079cf7e20307d388a10be2c7ff033ffdff01d4e1ca077d01c080e0091ffeff35a8820710809f000114e1e754bc910114e1e735d0c70301efffff0284e1e8050686db41a59e072ed715eca5017d0001018081e1018081e2033ffdff00010ee8c6a700010696f19500010696f1950696f196030ee8c6a714ffb7be050b9ae8b71a83aee00502e595df0dd887c80301bfffe1029094bd037d3ffefe051ffeff1ffffe050792c90001018081e10fb2e8bd0102e595df04c8a5df03018081e101d8fde9033ffefd01c080e0052791c92791ca0308edd501fba6c80102e595df04dfffe80104bad7b500010ee8c6a70ee8c6a80306e0918100010ee8c6a7148399ca0106e0918115c8d7aa0504bad7b50b9ae8b80502e595df079fed960501efffff04d595e00506b5b316b5d40701c2c30007e72fafd821).1
set_option maxHeartbeats 0 in
theorem good48 : sharpCheck [([132071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],132072), ([195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],195072), ([524287, 196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288), ([210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],210944), ([262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],262112), ([372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],372872)] 64 [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed48 = true := by decide +kernel

def packed49 : SharpCert := (decodeCert 64 262112 0x12fff00010fcfff0783a7010ffffd00012fff00010fcfff1ffffe074100012fff00010fcfff00010d9ffb000108888700010d9ffb15a884050ffffd000115a88315a884030ffffd0ffffe032fff00010fcfff2d9ffa09411080c20704bb9d00014102e8b80141420304bb9d04bbe00502d6e900012fff00010fcfff00012fff00010fcfff108080054100012fff00010fcfff00010d9ffb0d9ffc030ffffd00010ffffd0ffffe032fff000110affd10affe030fcfff1ffffe07411080c2070792871792ca09028cad000102bdf1000102bdf102bdf2030dc28d000102bdf100010d9ffb0d9ffc030ffffd00010ffffd0ffffe0302bdf112bdf0050dc28d19b9c50541000102bdf1000102bdf102bdf2030dc28d00010d9ffb00010d9ffb0d9ffc030ffffd0ed2dc010ffffd0ffffe0302bdf100010d9ffb000101dd818d00010ae3a3a50ae3a3a6030d9ffb01eaa18a050ffffd70d9f20102bdf1639e92070dc28d2d9ffa09411080c207079287000102bdf1000102bdf102bdf2030dc28d00010d9ffb00010d9ffb0d9ffc030ffffd62daad010ffffd0ffffe0302bdf144f4d9010d9ffb000101d4c2896684c10102bfffef0494c1fa050ffffd0f8896c50102bdf14aa5ae070dc28d2d9ffa0941000102bdf11cd6b2011d9ff90db8e9d80102bdf11fddec050dc28d0001019ffff9019ffffa0341158cc9070792871792ca09028cad199ef80b06e1a72080a00f).1
set_option maxHeartbeats 0 in
theorem good49 : sharpCheck [] 64 [262111, 210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 262112 packed49 = true := by decide +kernel

def packed50 : SharpCert := (decodeCert 64 8192 0x10cd4bf00012fff000102fbbf00010cd4bf1080800704bbdf000102d6e900012fff00010fcfff108080050792c90792ca03028cad00010cd4bf00010cd4bf0cd4c0030792c9000102bdf102bdf2030dc28d0dc28e030792c90792ca03028cad15f3b80706e1a7000102fbbf00010cd4bf00012fff000102fbbf00010cd4bf108080074100012fff000102fbbf00010cd4bf000107afd700010ffffd0ffffe032fff000102fbbf00010cd4bf17afd809411080c20904bb9d000141420304bb9d04bb9e0302d6e900010fcfff00012fff00010fcfff108080054100012fff00010fcfff00012fff00010fcfff10808005411080c20707928716e2ca07028cad00010cd4bf000102bdf102bdf2036dcd00010cd4bf0dc28e054100010cd4bf000102bdf1000102bdf102bdf2036dcd00010cd4bf10808007410cd58205079287000102bdf1000102bdf102bdf2030dc28d1080800541000102bdf102bdf2030dc28d000102bdf10fc6c90102bdf102bdf2030dc28d10808005410dc2d0050792870792ca05028cad15f3b80906e1a71fd0a00f038fdf00010fcfff00012fff00010fcfff1080800504bbdf000102d6e900010fcfff00012fff00010fcfff108080050792c916e2ca05028cad000102bdf102bdf2030dc28d000102bdf1000102bdf102bdf2030dc28d108080050792c9000102bdf1000102bdf102bdf2030dc28d000102bdf100010d9ffb0d9ffc037d7e030ffeff00017d7e030ffeff0fff800302bdf112bcf2050dc28d108080050792c91792ca07028cad16e1860706e1a700038fdf22e0800d709700010792c900010792c90792ca03028cad00010792c90ae880010792c90792ca03028cad099ef80509f18709a7c4010792c903a2c6010792c90792ca03028cad03e1dc0112bdef12bdf0030dc28d0dc28e030792c900010dc28d038ba9d6017ffcf17ffcf20312bdef0db79bca010dc28d29e3cd050792c914d4d805028cad099ef80509f187139080077097148098090be700010792c900010792c90792ca0308edd50589d50141000109eaa109eaa2031ffffd1ffffe03414203079287000109eaa109eaa2031ffffd1ffffe0341000109eaa1000109eaa109eaa2031ffffd29eaa0054142030792870792ca0508edd51080a007038fdf00010792c900017d7e031ffeff1fff80030792c90792ca0308edd500011ffffd1ffffe034161b9e2014142030792873fecc0010286809f028680a00305d9ffbf05d9ffc00341000105da808105da8082030792870792ca0508edd51080a007038fdf139080077bff148c80095eef0001099ef70001099ef7099ef80306e1a700014100011ffffd1ffffe03414203099eb501e6fe010dc28d0dc28e0341000112bdef048be2d30112bdef12bdf0030dc28d1ffffe05414203099eb5099ef80506e1a71080a00704eacf14eaf007019c8b000110809f2fea0141000115a88315a884031ffffd1ffffe034142030fffdd1080a005038fdf00017d000115a88315a884037d02b3ec031ffeff1ffffe0510809f000101aacfff01aad0800355a7ff55a8800315a88322f4ee011ffffd35a882054128c6bc0155a7ff55a8800335a8c335a8c4030fffdd32819f05038fdf1390800502f6fb1686fc072ed700010792c90792ca0308edd5000141000141420307928700014113cced011ffffd1ffffe034142030792870792ca0508edd51080a00706b5b30fa38a0501c2c308f5ea01099ef7000112bcf112bcf2030dc28d0dc28e03099ef7099ef80306e1a7000109eaa109eaa2031ffffd1ffffe0341000109eaa1000160f3b9000109eaa16adddc051ffffd29eaa0054111918c03099eb5000112bdef1e8af7010dc28d1ffffe054114889c010dc28d01e0daea01410dc2d005099eb50cf4ae0506e1a71080a007038fdf00017d7e031ffeff1fff8003099ef7068ae5013ffefd3ffefe0312bcf112bcf2030dc28d6ee9c2017d019f9ca00112bcf10001028ff386df000102a7deafff000102a7deafff02a7deb0800304c3919ebf06eaefcec0050194e2efb103a4d5f692050dc28d1ffffe07099ef716e1860506e1a70001019fed950001019fed95019fed960307dfffdf08ffecf6054102c6e3cc010fffdd10b18505038fdf1390800704e89717f8980907e700479f0068870001868f00017d000115a88315a884037d09c5c7031ffeff1ffffe05099ef700010dc28d00017d32ffc6013ffdff3ffe80037d01c4bd0312bcf159f799017d01898edc0112bcf112bdf0050dc28d1ffffe07099ef716e1860536eb000115a98115a982031ffeff000115a883000101aacfff01aad0800355a7ff55a8800315a88315a884037d000101aacfff01aad080032ad283000102b5b8ff000122d480bf22d480c00302b5b8ff02b5b98003049ff6dd06d5afde052ad28345cff1032ad5fb55a8800515a883000104cac8e104cac8e2032ad5fb000116aa9afd16aa9afe0301809adf2bd5b0f80101809adf01809ae00314d4d89d15d4f2fe0515a8833ffe80057d208f8b051ffeff35a88207099ef719d9db013ffefd3ffefe0312bcf15086f80116e185299df80536eb29d4e40706aabb000101aacfff01aad0800355a7ff55a8800315a8832bc6f2011ffffd35a882054171da8c0155a7ff55a8800335a8c335a8c403099eb52ac8ab0136eb000116aa9afd16aa9afe0301809adf25d1ccc00101809adf01809ae00314d4d89d15d4f2fe053efde543b1d40306aabb37e491090ab5971ab5b80960c7000115a98115a982031ffeff000115a883000115a88315a884037d0dd889012ad5fb2ad5fc0315a88300012ad5fb000120a0c120a0c203018aafbd018aafbe032ad2830001018aafbd0001018aabfb87018aabfb880306feddfd0bd397c80320a0c10001289f80df289f80e003018aafbd0291a9e7052ad28301b581c2052ad5fb55a8800515a8833ffe80057d15a982051ffeff35a882070792c905ed8cdb0101f4ffc102bfc286037d000105cb809f0b8b88b90105cb809f05cb80a00301f580bf07c080e0051ffeff29a19a050792c91d90ba03028cad09d1830112bcf1000101dcc59f01dcc5a00308d4808108d48082033ffefd01f3c7a60312bcf112bcf2030dc28d07ccffb2011cfbf9ff00014a818d87000140aaedff018aabfb88050993fe81268ff882057d00011babb7b5000102dfdfffff0f8d9bbac40102dfdfffff04a699edc80307db80cac90abae0caca051babb7b51d84f7af0301d3fe9f0001039680ffff03968180800304e1ff809f04e1ff80a00307c080df24bfb6b6071ffeff4a9cbf050792c90001029c9289029c928a03028cad299df80906e1a7000120a0c1000120a0c120a0c203018aafbd01aad0800555a7ff55a8800345a8a145a8a2030b95df3b95800b04a9ff2c94c025).1
set_option maxHeartbeats 0 in
theorem good50 : sharpCheck [([108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],108632), ([121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],121952), ([131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072), ([262111, 210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],262112)] 64 [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed50 = true := by decide +kernel

def packed51 : SharpCert := (decodeCert 64 37592 0x107e70001138fff1390800304e8970001138fff1390800304e89704e8980307e704f080050395ff000117ffff188080030395ff039680031ed10001138fff000102b3cf00010dccaf000102b3cf10808005138fff15c3d00504e8970001138fff01a7f9ba010192eb9d0192eb9e0352eba104bbcff2011ffffd72eba005138fff1390800304e89717f8980507e700010dccaf000102b3cf00010ffffd000167d167d20352eba152eba2030ffffd0ffffe030dccaf00011dccad1dccae0302b3cf1ffffe07138fff00011d9ff914a59d0162eb9f62eba0030dccaf00010bb4d0fd0bb4d0fe0302a5d6bb02a5d6bc0325d6dd25d6de036d94bf6d94c00370b7cf70b7d00302b3cf00013fffe53dc5f2013fffe53fffe6032d94d9000103b4d2e503b4d2e60302a5d6bb02a5d6bc0325d6dd00010fd2870fd2880307fffe9701809da0010fd28700011ff0aeb900014badbc97000103b4d3868703b4d38688034badbc974badbc980303b6c9eebf0481f7aad80539a5ff9f39a5ffa0030fd287208080c20507fffe97088fd0a00503b4d2e511e6d6c701208fbacd208fbace0302a5d6bb0ddaa7ba0725d6dd0296d8f9033fffe507e0f298011ddaa5c11ddaa5c20325d6dd2fd6b2ce013fffe565d6c4052d94d90192eb9e0745cba5000117fffc9f17fffca00303b4d2df03b4d2e00303fe8d8507a5f0c2030d9ffb00010ff0abff2dd78ad6010fcfd0811fbffc82051ffffd01dfffe00b138fff40affa0904e897000119d7f89719d7f8980307e72880800b0395ff000101a2949f0284f58a0105cb809f05cb80a0030fa98102bb92b40101d3fe9f000103eaa0dd03eaa0de0322e5d79f22e5d7a0031ecff89f1ecff8a00305daa9a107aea7c2050192eb9d02fdb1f30572eb9f0294ffc0051b95ff1b9680031ed11bb4d20b24f30001138fff1390800304efff000104e79104e792031ffffd1ffffe03138fff000101bb98cf01bb98d00324e78f000102b3cbff1c84c18e0170b7f7ff70b7f8800302b3cbff02b3cc800317fffc9f1ab3c8a00507dfffdf09d3e88903138fff37f7900504efff1880800503b4d100010181f6a75f8ca90102a5d6bb02a5d6bc0310f4f5000102a5d6bb02a5d6bc0310f4f510f4f6030181f6a70192eb9e054e848f00010487d99f0396bebe010487d99f0487d9a00324f48706dbc3cc0104accda704accda80303e1d1e7088e9f9007409be10290969a0724f308c9c60701f1b9000101e5d78101e5d782031ffffd1ffffe031dcaff1dcb80030fa705e2900d).1
set_option maxHeartbeats 0 in
theorem good51 : sharpCheck [] 64 [37591, 11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 37592 packed51 = true := by decide +kernel

def packed52 : SharpCert := (decodeCert 64 5504 0x147ff00010fa700010fa70fa80359a5000103b7f503b7f60301ccaf01ccb0035db1000104c48304c4840301efc9000104c483000117ffff1880800304c48304c48403239906febe012698a12698a20308c0bd00012698a104aee7aa010199e7bf0199e7c0032698a101a0befd0308c0bd2ed8e00517bfbf1ffffe0517ffff1aca870304e79d0ba5b60301ccaf06b3ce075db102ccfc0507ff000107e7000101f19b000107e701f9840501afa7000101afa701afa80303d3d7000101afa7000101afa701afa80303d3d70583800557a7000107e707e80303b4d1000107e700010b9fff000117f89717f8980307e70ba7e80503b4d103bcba0502a5d505daa80501bed707a0e80b0b9f000101c2c3000107e7000101cae3000101c2c3000107e703959007479f000107e707e803479f47a00301ee97000160c700010395ff0396800343c50001479f0001479f47a0030392a503d9c60501a9b9000104efff04f08003479f0001479f47a00304bbdf0583800547ff0184fa0105caff05cb80030fa70059a500010792c900010792c90792ca0305d8e9000105d8e905d8ea030b8ce30de38f0107e7000102b3cf00010dccaf000102b3cf108080050792c9000102b3cf00010dccaf18bb820102b3cf108080050792c909c69a0505d8e900010792c95d98fc011ffffd1ffffe030792c90792ca0305d8e90cebb4050b8ce321fe830107e71ab3d00b03d9c52f82f9010792c901e595900114c6fb2aaea40502da871eb3ce0d70d108eecc170ebf000101afa7000101afa701afa80304aaff00011ffffd1ffffe0317ffff1880800305daa705daa80301d8b707b2e00703e9000107e7000171f7000171f771f80304e897000104e89704e8980307e705e1f8070395ff00010395ff0396800302b4ff000117ffff000101f7ffdf01f7ffe00305caff1dcb800501ebc90ba0fe0904cd000104efff00010bfdb500010bfdb50bfdb60304efff10edb605479f000117ffff18808003479f47a003059387000104acce9f27f89d8f0104acce9f068895cb0304a492a708d0e0c80501e0ef0cab980904e70004b900010fcfff0a83d4012fff00010fcfff10808005099ef7000102bdf102bdf2030dc28d06d6d50102bdf13d83af010ffffd0ffffe0302bdf10e8cfa030dc28d10808005099ef716e1860507efe703e3a3012fff00010fcfff000115a88352fc9b0115a88315a884030ffffd54db9f0115a883059dfae10115a88315a884030ffffd25a882052fff05e2c20110affd10affe030fcfff35a88209029dc1000125a88102a5ea0155a7ff55a8800325a88125a882032fff00010fcfff00016ad7f7000116f7fdbeef2cacba93bc012cf8f68bff43f0f3caf00561dff3df6ecbe2a00313ea80a52587e99e036ad7f705a9a5e10315a883000106cdffff0001018aafff00010fcfd08117a88082071ffffd019ffffa07029dc137c5c4090781b50298fe0102bdf10a8794010dc28d0001048abbd506dbb79b01019ffff905aabbd005029dc102afe598010781b5199ef80907efe7218ee00b02fd9f23feae011ffffd1ffffe03148bff148c800303ec97249cb90107e7000111ebdf00010198ebfd0001659e9f659ea00311ebdf000105ffe0ab05ffe0ac0311ebdf11ebe00343c3fd00010ffdfd0001059b83810797beb5010ffdfd05ab81800555a0a1000104eac88b00010394d6fd0001059b838111fdefa50107fefebf01d0e9969b0125efffffff25f08080800306cdb180bf06cdb180c00307fefebf24e2b28b0301a7eae2ff01afe9e1c005659e9f0dffc0ac0911ebdf0001019abff300010e91ac8b0fabec800543c3fd01bacdfe0955a7ff01aad7de0725a88100010fbffe810fbffe82032fff029bb3900127cfff01f7ffe00b07c4b92f94ba0f10c502d28019).1
set_option maxHeartbeats 0 in
theorem good52 : sharpCheck [([8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([37591, 11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],37592)] 64 [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 5504 packed52 = true := by decide +kernel

def packed53 : SharpCert := (decodeCert 64 1048448 0x132b799000103c0feb100010fff83ff000132b799000103c0feb101c798c0010fff83ff13f2b9cc07069ffbff00010fff83ff0fff848003069ffbff069ffc80030aabafff000103c0feb103c0feb2030fff83ff000103c0feb1000103c0feb103c0feb2030fff83ff13c082b205069ffbff00010fff83ff00016d949ff76d949ff80362ecbfff62ecc080030fff83ff10848afc03069ffbff169f8080050aabafff20cab0800702a0c78d000132b799000103c0feb1000103c0feb103c0feb2030fff83ff000132b799000103c0feb1000103c0feb103c0feb2030fff83ff13f2b9cc07069ffbff00010fff83ff00016bbdfbf56bbdfbf603068080a087068080a0880301d080dff702a5b399cc030fff83ff109ec68703069ffbff169f8080050ccbf78d26deacda0b0194a8f1000113c082b1000113c082b113c082b203069ffbff000124d4baa1000148bfe5d501b685d7cb0148bfe5d548bfe5d60324d4baa16d949ff80572ebc3ff0197bffea205069ffbff199a9b95030aabafff000106ed94bfff06ed94c080035fabc1cd66f3d7e303248baeb13cf4f69a0302a0c78d3bd1a5ab010194a8f127c09eb20b03ffe09f000110f492f300012b86d4e92b86d4ea0333f2b5c933f2b5ca0303f3b5cb19978cd3010fff83ff00016d949ff7000104bea6f9c7000101c1d9a6bf000104bea6f9c7068080a088056d949ff705abbb99c0054e84f7bf0001068080a0870001539fffff0fc9c6f0ec0117ac9fbfff17ac9fc08003539fffff04d2ffb5af03068080a08706d3a0a0880501bb9997b707bb99b7c00510f492f3000103bbe8f18700010df0c0bfff0df0c0c0800314c3d6cef701d9edc9a9c30103bbe8f18717ffbfc0800507cc8dcab30b87f6bbbc0503f3b5cb000101a0c2f1eeff01a0c2f1ef800370e19eac9f03c08a85c8d20103b99c889b9f03b99c889ba00346abf0e4df01b78d8f9180050fff83ff01dfffe3f80b069ffbff000103bbe8f187000143f5cefb000143f5cefb43f5cefc0303bbe8f18703ffdec0840506ed94bfff0aa8fdb18805798bbfff0185f890d00311e0809f3ce6c8e00b07c080df33b2b6cc13).1
set_option maxHeartbeats 0 in
theorem good53 : sharpCheck [] 64 [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1048448 packed53 = true := by decide +kernel

def packed54 : SharpCert := (decodeCert 64 1048574 0x103f3b5cb0001028fdbdf00010ba2e9b9000102ccbee5000103f3b5cb0001028fdbdf000103f3b5cb0001028fdbdf068391ac050ba2e9b9000102ccbee513f2b9cc09069ffbff00010defa89f0001028fdbdf00010defa89f0fff848005069ffbff148fa4a00504a0aaff00010fff83ff0fff848003069ffbff00010fff83ff000114e7c8bf05e4f4eb010fff83ff24e6ccc005069ffbff169f80800504a0aaff0ac0a78005068b84ff00010fff83ff0fff848003069ffbff00010fff83ff00016d949ff76d949ff80362ecbfff62ecc080030fff83ff0fff848003069ffbff169f8080050aabafff10cbac800502a0c78d000103f3b5cb00010db2c599000102ccbee5000103f3b5cb00015ab2eb975ab2eb98030db2c59919c985b5010db2c5990db2c59a0302ccbee513f2b9cc07069ffbff00010fff83ff000105fffff08700012fff00016bbdfbf56bbdfbf6032fff30800305fffff087068080a0880501d080dff707d080d080050fff83ff0fff848003069ffbff169f80800504a0aaff00010fff83ff00012fff079eb591fd012fff30800307d080cfff07d0818080050fff83ff1efcd3d603069ffbff2fb7c7d70104a0aaff1abfab800708abcc8d26deacda0d0194a8f100010ba2e9b9000102ccbee500015cc2c6f70587d2b6010ba2e9b928aad7eb0102ccbee56ab1ef9807069ffbff0ae2b19c010defa89f00016d949ff76d949ff80364fc9bdf000109a6bfffa9000109a6bfffa909a6bfffaa032fff000109a6bfffa921d38db7a0012fff09a6c0afaa0507d290abdf10f8d0db8a070defa89f72ebc48005069ffbff148fa4a00504a0aaff00016d949ff700012fff30800305fffff08705fffff088036d949ff76d949ff80372ebc3ff01dfffe3f805069ffbff0be4d795cd012fff00010fe1c4d896dd09d49d9dc599010df083fffaa100014bfbcc9cb2ff2ef18c9aed86010fe1c4d896dd0492af8696cc85010df083fffaa169cd94f4c480071ff7fbffffff3dc9c4d89180072fff08faf1f4b90306ed948fff06ed94c08005798bbfff029698aba70304a0aaff0bcdf5b005068b84ff4691c4d20102a0c78d0001039f95c1c700017d9de2a5049cb3a3ee050194a8f121efc4a00f0bbfe08133b2b5ce15).1
set_option maxHeartbeats 0 in
theorem good54 : sharpCheck [] 64 [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1048574 packed54 = true := by decide +kernel

def packed55 : SharpCert := (decodeCert 64 1572608 0x105948991059489920304e48697000105948991000102a0c78d00010594899107b4d0a00504e4869709f88faa0576a2c70001068b84ff000107b4d09f000102ccbee502ccbee603069ffbff000104a0aaff0001068b84ff000107b4d09f17fffca00904e48697000140bed3a740bed3a80320bed7a920bed7aa0306a0afc7000140bed3a740bed3a80320bed7a900017781a6f7000148bfe5d50001088fd4ea9f088fd4eaa003068080a087068080a0880348bfe5d501fcf4d2a40336c2d3cf0001068080a0875880a28bc2017f82b9a506ff82d9ae0540bed3a701bfc18cce0720bed7a90197bffea20506a0afc726df86f2050aaafcb750f8e8d6fd0127feffbfff27feffc0800307e08083ff08c49acad20310cbabff139ef093030c98d6b7349bd8830776a2c71399fe800925d79f000105bfd787000108ecbae5000104a0aaff000105bfd78712ccbcee074badf700014badf74badf80302a0c78d000104a0aaff000105bfd787000108ecbae5000104a0aaff000105bfd78712ccbcee0702ebf5850ccbf78e0705948991000108ecbae511e3ad860104a0aaff000105bfd78700010ba2e9b9000108ecbae52cd5cb01148fa49f148fa4a00304a0aaff000104a0aaff04a0ab800305bfd7871defa6a8094badf70385bfa00109e0828709e08288034badf74badf80302a0c78d000108ecbae5000104a0aaff000104a0aaff04a0ab800305bfd78700011df298c3000108ecbae5000140bed3a740bed3a80326ded3a926ded3aa0304a0aaff0bed87e00105bfd78730bed5b20902ebf58515b8b1f409059489911accbb860d04e48697000124d4baa124d4baa20352acecd5000124d4baa1000106c8c085dd06c8c085de0324d4baa124d4baa20311ee99ad000106c8c085dd06c8c085de0324d4baa100010abaa385910abaa385920306ed94bfff06ed94c0800311ee99ad36c2d3d00540bed3a77781a6f8073da2d9e101a2d8aadf05019bf9e713bfd5a00d01a081df07a081e009).1
set_option maxHeartbeats 0 in
theorem good55 : sharpCheck [] 64 [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1572608 packed55 = true := by decide +kernel

def packed56 : SharpCert := (decodeCert 64 524288 0x176a2c7000176a2c776a2c80325d79f000176a2c7000104e4869704e486980376a2c776a2c80325d79f019bf9e8050184dadf000176a2c707e88dea0103ffe09f03ffe0a00304e4869705c2d68d0376a2c702e9b3c90325d79f000104e48697000104809df704809df80303ffe09f000109dfcebf09dfcec00304809df7000109dfcebf1ec2c18701798bf3c7798bf3c80309dfcebf09dfcec00304809df70ddfecb80503ffe09f07fffe980504e4869708e3e6b80576a2c7000109e082871ec6efb90304809df7000109e08287000119dffeb136b7cdda0109e0828723c080ba0504809df70de0a0800503ffe09f13b8daaf01169effff169f80800309e08287000103c8d282b903c8d282ba0307fffe9716f9deb50505daa8df1186cef50725d79f06808080070184dadf02a0d4c8071ba6ff001693df000106bae7df06bae7e00303ffe09f000103858d9f000103858d9f03858da00306bae7df000103858d9f000103858d9f03858da00306bae7df09bff5800503ffe09f0dbfd5a00703b1ade7000109bff4ff00010ac0a6ff0ac0a7800309bff4ff09bff5800303ffe09f00010fff83ff0fff8480030ac0a6ff00010fff83ff000162ecbfff000107d080ffff07d0818080030fff83ff72ebc480050ac0a6ff1abfab800509bff4ff259a8bff010186ebdfff0186ebe0800303ffe09f17fffca00703b1ade710f183880702a8faf7000110fffd000105d8c6848101a8f68eca0110fffd000110fffd10fffe0303b19d8883000102e2bad089000102e2bad08902e2bad08a03019da3eff903f59ed2b30102e2bad08906d4ee88ade40102c080c2fff902c080c2fffa030bffdec081109c85aae70302e2bad08902e2bad08a03019da3eff903ffdec0840510fffd0001019da3eff942bbbbe6a6c00105a7ef8080ff0690a9e298ae0302cee2dc908505e487f7899903019da3eff9038fec8be50310fffd019db4eff80503b19d888307b18cc8860902a7a8fbfd05d8d784800702a583a4ff07fddaa9800701dbecdf0fa3b3df0909eaa1007d001ffeff02fbf9c811).1
set_option maxHeartbeats 0 in
theorem good56 : sharpCheck [([1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1048448), ([1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1048574), ([1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1572608)] 64 [524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed56 = true := by decide +kernel

def packed57 : SharpCert := (decodeCert 64 131072 0x11ba6ff00011ba6ff1ba780031693df17a18f011693df1693e00309eb9f000104d8fd0001018081e1018081e20304d8fd04d8fe031ba6ff000125d79f25d7a003018081e1018081e20304d8fd000125d79f25d7a003018081e101c2dae90125d79f06c2f08d01018081e101a5d9820504d8fd0184dae0051ba6ff2b8dfb051693df0001018081e1000125d79f10928a0107b18e8707b18e880302a8faf704d7b6be0325d79f01b7e9ff03018081e101a5d982051ffffd000102a8faf702a8faf80325d79f000102a8faf7000102bac9e700012e848bc92e848bca0302bac9e702bac9e8030ddaa6f71094f0e00525d79f02ced29805018081e1000120bed7a920bed7aa030dc5b49f05d6a6e00120bed7a9000152acecd50001068080a087068080a088036d949ff70001088fd4ea9f088fd4eaa00306ed94bfff06ed94c0800311ee99ad2988b9ea970106ff82d9ad0996e9a5810340bed3a701bfc18cce0720bed7a972ebc480050dc5b49f2e848bca0511bac9e11efffe82051ffffd01c5d980071693df01b695c00709eb9f3ffefe091db1ff000101a081df000125d79f65d889010ddaa6f70ddaa6f80325d79f01d183cc0301a081df01c5d980051ffeff00010194a8f10194a8f20309da88ff000114e7c8bf00015ab4fbff5ab4fc80030fff83ff0001068080a087068080a0880375cbe3f7000103bbe8f18703bbe8f1880306f5cc83ff06f5cc8480036ab3ffff01dfffe3f8051ddaa4ff42c0f1c00701e5d7ff0bbfe180051db1ff01ddb2e00702ccff000196df000176a2c776a2c80325d79f000176a2c7000176a2c776a2c80325d79f019bf9e80501a081df000176a2c705a7ded40125d79f000109e0828709e08288030dfffe970dfffe980301a081df02bbfbc8071ffeff000133c9ffc7000133c9ffc733c9ffc80362ecbfff0efdefb50107d080ffff07d0818080032fbf80ff01c5f5c0c8072195df0286ede00916e99f73a5800f).1
set_option maxHeartbeats 0 in
theorem good57 : sharpCheck [([524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288)] 64 [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed57 = true := by decide +kernel

def packed58 : SharpCert := (decodeCert 64 210944 0x11ffeff1fff80031ffeff00011ffe8100011ba6ff1ba780031ffe811ffe82037d00011ba6ff000104d8fd04d8fe031ba6ff1ba780031ffe81000104d8fd04d8fe031ba6ff15d6ec0104d8fd2af8f00101a5d98101a5d9820304d8fd05dea4031ba6ff1ffffe051ffe813ba582057d3ba680071ffeff3ffe80070196df00011ffeff1fff80031ffeff00011ffe8101a5d1b10101c5d8ff01c5d980031ffe812b9d82037d01c1a2d30101a5d98101a5d982031ffffd000105daa8df05daa8e00301c5d8ff01c5d980031ffe811fbbf599017d3ffefe071ffeff3ffe80070196df2195e0050ee9bf00011ba6ff00011ba6ff1ba780033ffdff00011398ada7000102a0c78d000108b2a9ff000115b8f4b51deb9eb6050194a8f1000108b2a9ff00011398ada7000102a0c78d000108b2a9ff000115b8f4b51deb9eb6050194a8f11effc7a80903ffe09f000114e7c8bf000104ffd8d7000114e7c8bf000104ffd8d719e7a1980508b2a9ff000114e7c8bf00010db282d72299cb98051398ada7438b9edb0120caafff20cab0800302a0c78d00015ab4f59f02e19eefb8015ab4f59f5ab4f5a00304ffd8d7000102acfb938f02acfb93900308b2a9ff000107ddb382d707ddb382d80315b8f4b57d9fecae090194a8f1000108b7cadf08b7cae0035fb4cdf70001019da3a49f0001019da3a49f019da3a4a00305a885c5c73ecabbc6f1012b9885c5c72b9885c5c80302acfb938f08f2a3fcf8071effc7a77eb495a00503ffe09f3ce6c8e00f07dfffdf22acfda80b41000102a0c78d000115b8f4b515b8f4b6030194a8f1000102a0c78d000115b8f4b515b8f4b6030194a8f116c988d4050bdfe0c10f94d0c20701969d1bf5e0ca010ee9bf6ba5a00b038fdf338f8009).1
set_option maxHeartbeats 0 in
theorem good58 : sharpCheck [] 64 [210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 210944 packed58 = true := by decide +kernel

def packed59 : SharpCert := (decodeCert 64 8192 0x101f489000106e1a708d5b205038fdf000101f489000106e1a708d5b205038fdf038fe00304efff000101f489000106e1a7000106948d000101f4890001099eb5099eb60306e1a70ee9c007038fdf000101f489000106e1a7000106948d000101f489000106e1a70ee9c007038fdf0be5920704efff10d59209479f000106e1a706e1a80307ffdf0001088897000106e1a7000141420301969d00010888970001414203099eb5099eb60306e1a70fffde0707ffdf16e9a007479f08c78005688707b7b501038fdf038fe00304efff000110809f000102ccff02cd800341000102ccff02cd80034142030fffdd1080a005038fdf000110809f00010ad4ff0ad580034100010ad4ff0ad580034142030fffdd1080a005038fdf1390800504efff1880800701afa7069fa80504aaff000102ccff000109eaa109eaa2037d7e031db1ff000102ccff1fff80050196df02aafd010196df0196e0030ee9bf000102ccff000109eaa100011693df000109eaa11ffe82051db2fd00011ffe811ffe82031db2fd1db2fe0302ccff29eaa007410001279d9f000102ccff00011ba6ff1ba780031693df00011693df1693e00309eaa100011ba6ff0dfbd9011ba6ff1ba780031693df01f7a3da0101c5d8ff01c5d980031693df198ba90309eaa13ba582071db2fd000101c5d8ff01c5d980031ffe81000109da88ff0dbe87dd0114e7c8bf00015ab4fbff5ab4fc80032dd9a8ff42c0f1c00501e5d7810bbfe082051db2fd3db1800502ccff4cefec094129eae20701969d00011ffe811ffe82031ffffd1ffffe03410da9a2850105daa8df05daa8e00301c5d8ff01d5b882031ffe81000133c9ffc7000133c9ffc733c9ffc80362ecbfff36e7f8c1012fff000127fefffeff27feffff80032fff30800307d080cfff07d0818080052fbf808101c5f5bfca071ffffd62d388054106d2cd0301969d0196e0050ee9bf17acf609038fdf0004efff0005daa720a7a80d01e5d70fbfe00d).1
set_option maxHeartbeats 0 in
theorem good59 : sharpCheck [([131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072), ([210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],210944)] 64 [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed59 = true := by decide +kernel

def packed60 : SharpCert := (decodeCert 64 24572 0x102ccff00010db1df000102ccff0ffee0050196df00010196df0196e00311f99f000110819d10819e030ffedf0ffee0030196df000110819d10819e030ffedf0ffee0030196df0196e00311f99f1390800504efff00012ca985000119ebbf00010591d90591da032ca985000119ebbf4694c6050db1df1dedcc010db1df0db1e00302ccff00010591d900010591d90591da032ca985000109eaa14c9980010591d900010184dadf0184dae0030591d90591da032ca98501a6bdc70125d49f25d4a00301b695bf01b9ce9c0309eaa13ba5820710819d000125d49f25d4a0030184dadf0184dae0030591d900010184dadf09aca1cb0105ffffff0d96e0d1030184dadf018887ff030591d90189ecba052ca985000103b1ade703b1ade80302a8fdf702a8fdf80325d49f000103b1ade702a6feef0103b1ade703b1ade80302a8fdf7000102bac9e701859fdde5016ec287c76ec287c80302bac9e705ebbac30307fffe976891a0c40101b199f88100010280948fff0001019da3eff9019da3effa030280948fff02809490800301b199f88103b1ae88820502a7a8fbfd03d8c2f4800501a6acacd70001019da3efff02e895ae80aa01019da3efff01ee80e9b60306ff83b0d7089ca7a0d80578fccfc703aee9a4c80505daabdf1094f3e00725d49f068080800701b695bf01ddf7890509eaa100010d8efbff0d8efc800325d49f00014badf74badf80302a0d8a7000102ec869f02ec86a0030b93f7f70db4d0a00501bfffe1029bbdfa0510819d0197d7d9090db1df000125d49f25d4a00301ddb2df01ddb2e00302ccff5ba5800d0196df00014694c532edf5014694c54b92fe030ffedf000125d49f000107fffe9707fffe980305daabdf05daabe00325d49f25d4a0030189ecb90aaac4f2010789ecb90789ecba035693a50285d480070196df57aa860716e99f6e93a60d06c083218d840b).1
set_option maxHeartbeats 0 in
theorem good60 : sharpCheck [] 64 [24571, 9397, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 24572 packed60 = true := by decide +kernel

def packed61 : SharpCert := (decodeCert 64 6144 0x159a500010cb5000159a5000103b7f503b7f60301ccaf01ccb0030cb565dc0558fb01b9f90102a5d502a5d60365db000101afa7000101afa701afa80304aaff000116e99f000110819d10819e030ffedf0ffee0030196df000110819d10819e030ffedf0ffee0030196df0196e00316e99f1880800503b4d100014ba69f00010181fa870181fa880317c69f4e88ed0117c69f17c6a0034ba69f62ecc0050ffedf00010181fa87000102a8f5e3000103b1b3bd000103b1b3bd03b1b3be03039fa7000107b4d09f000107b4d09f07b4d0a00303b1b3bd000104c3acf99f04c3acf9a00303b1b3bd06bbc69b03039fa70ae9a3860702a5d6bb05daa9a20710f19508eea5930110f1956bb1f9030181fa8703bbe1820717c69f000103d087ff03d08880035ba4ff02abb1b8070196df54ced60102a5d6bb02a5d6bc030192eb9d0192eb9e037481ff748280031a9df176d9d20902a5d51cc3c80765db06c0840758fb0396c9050b9f0001059387000103b4d1000103b4d103b4d20302a5d505daa80559a5000104e79d000117ffff1880800304e79d04e79e0301ccaf06b3ce050cb5000104efff00010be59100010be5910be5920304efff10d59205479f0b85da01479f47a003059387000102ccff1092d90110819d10819e030db1df2d91e70110819d10819e030db1df168baa0302ccff0ffee005138fff000101f5d89f01f5d8a0030ffedf02fbd48f0125e2bf0892909c0125e2bf25e2c00307ba9d9f07dfffe005138fff238ee0050acaa720a7a80765db0bb08409649b06dd800912a90076c50489d60309b50004b900010781b5000107efe70ef19e0506f19f0001088897000107efe700010196df00010186e100010196df00010186e1029dc2050781b50001029dc1029dc2030781b50781b60307efe7118ee00906f19f16e9a00707c4b90eb5da050bc501f5d811).1
set_option maxHeartbeats 0 in
theorem good61 : sharpCheck [([8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([24571, 9397, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],24572)] 64 [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 6144 packed61 = true := by decide +kernel

def packed62 : SharpCert := (decodeCert 64 56822 0x109eb9f09eba00315a9ff000109eb9f09eba00315a9ff15aa80030887ff000102ccff000109eaa1000131badf000109eaa13ba582057d000131badf000109eaa1000104d8fd000131badf00013693dd3693de0309eaa13ffe80077d3ba6800715a9ff000109eaa1000109eaa109eaa2037d01c7b3f5013693dd3693de0309eaa136eb8f013693dd03a5d2cc010192dcf700010686cde70becb5e1010686cde70686cde8030192dcf70799aae00502f28adf0484e7d80509eaa13ffe80057d09eba00515a9ff1f95a0070887ff00017d000102bbf78102bbf782033ffdff3ffe80037d30e9c0031db1ff1db2fe0502ccff29eaa00b0196df04aa8f017d00013ffdff00010cefd6810cefd682033ffdff0185d3e4037d3ffefe051ffeff1ffffe050196df0196e00308889700013ffefd3ffefe0312bcf112bcf2030af58d49b18f013ffefd3ffefe0312bcf1768383010af58d1db2800502ccff000102dbf9c902dbf9ca037d02f7cbff0102bbf78102bbf782033ffefd3ffefe0312bcf1000104c48adf04c48ae0031ffbb7000104c48adf05d8bdb90103b0c3bf03b0c3c00304c48adf0582a9d1031ffbb704e486980502eeb7b903929b9a050af58d15fc9e8f0102ccff1ffffe09099ef716e1860706e1a7000131badf00011f959f0283c6a7010192dcf700010686cde709aee9e2010686cde70686cde8030192dcf70799aae00502f28adf0484e7d8051f959f1f95a0030887ff4396bb0102ccff000101eedaff000101eedaff01eedb800301a9a1e7000101a9a1e701a9a1e8030197ae9701f2cfa70105efd49f05efd4a00304c48adf000119dffeb161d1f9eb0116a48aff308489b20502c0cfff08dbb6c6055ba4ff058ad080094101ab9fb30101a9a1e75ed191010197ae9701a2f587d60116a48aff16a48b800302c0cfff05c1c0c3035ba5c1039bf5c20701969d018ea9a8010ee9bf6ba5a00f038fdf00013ba5ff000102bbf781000101c4fbff01c4fc800308c583ff0001039ab481039ab4820305aacffd05aacffe0301eedaff00011398ada700010bf8daff1f9188a80502bbf7810cefd6820704d8fd05dcb6cd0102c0cfff02c0d080033ba5ff02fbf6800715a9ff00010799aadf0001239a84bf239a84c0030799aadf0987aab70303919fff0aaacae0051de4ff6eb5800709b4893cc38a11).1
set_option maxHeartbeats 0 in
theorem good62 : sharpCheck [] 64 [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 56822 packed62 = true := by decide +kernel

def packed63 : SharpCert := (decodeCert 64 131072 0x102ccff00010887ff000102ccff0ad580050196df0001088897000102ccff02c5860102ccff02cd8003099ef70bebf80506e1a7000102ccff00010887ff000102ccff0ad580054100010887ff000102ccff000108c19d08c19e030ce9df000108c19d08c19e030ce9df0ce9e0030887ff000102ccff17bee007410ad5c20701969d000141000141420301969d0196e005088897000102ccff00010af58d000109fcd109fcd2030af58d0af58e0302ccff0dc28e054100010af58d0af58e0302ccff000109fcd109fcd2030af58d000108c19d08c19e0309fcd1000108c19d68acaf0108c19d08c19e0309fcd112bdf0050af58d14f1e00502ccff0dc28e054102cdc205099eb50bebf80706e1a714f1ea0b038fdf00010ad4ff00010ad4ff0ad580030196df05a1a7010196df0196e003088897000109fcd100017d7e0308c09f08c0a00309fcd109fcd2030dc28d17bee005099ef7099ef80306e1a700010ad4ff000108c19d08c19e030ce9df07b2f9010ce9df0ce9e0030ad4ff17bee0054100010ad4ff00013ba5813ba5820308c19d00013ba58100013ba5813ba5820308c19d43e6a0050ce9df000108c19d02bfd6da0101bfffe101bfffe20308c19d109cd7030ce9df15aafe050ad4ff1ffffe07410ad5c20501969d000108c19d08c19e0317bedf17bee00341398fa80108c19d01a5e1a20117bedf1ffffe05410bbeec0301969d0196e00508889703abe1010dc28d000108c19d2685880108c19d08c19e0309fcd16fabe40108c19d000101c8c0ff01c8c1800309fcd112bdf0050dc28d1ffffe0741000109fcd1000101c8c0ff01c8c1800309fcd109fcd2030dc28d09b6e1d2010dfffe970dfffe980301bfffe101bfffe20308c19d10d7870107c8c0ff07c8c1800317bedf379d8d054117bfa207099eb516e1860706e1a71ad5a00b038fdf1de5800b04efff1acd800d).1
set_option maxHeartbeats 0 in
theorem good63 : sharpCheck [] 64 [131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed63 = true := by decide +kernel

def packed64 : SharpCert := (decodeCert 64 8192 0x101888f000101888f018890030599f300010888970001099ef7099ef80306e1a7000141000102ccff02cd800341420301969d0001088897000141000102ccff02cd8003414203099eb5099ef80506e1a71080a009038fdf0001088897000106e1a700014100010ad4ff0ad5800341420301969d000101969d01969e030888970001410001414203099eb5099ef80506e1a71080a009038fdf11f9a00704efff0004c4890001ddf91d8ba40d11c900010ee9bf0ee9c00307ffdf00010ee9bf0001410bf2b90141420301969d00014108a0b20141420301969d0196e0050ee9bf1080a00707ffdf16e9a00501888f00010196df00010196df0196e0030ee9bf00014100011ffffd1ffffe0341420301969d00014100011ffffd1ffffe0341420301969d0196e0050ee9bf1080a00707ffdf00013ba5ff3ba680031ffeff00013ba58100013ba5813ba582037d02a2849a01018081e1018081e20304d8fd75d5d401018081e1018081e20304d8fd04d8fe033ba58100012fa0f1000102a5a3f700012fa0f1000102a5a3f702d4c4ea05018081e1000109838bff09838c800301dcffb5000105a4a8c705a4a8c80319ceb7ff19ceb8800301dcffb501dcffb6032fa0f10184c7870103a5a5d905b1c6820704d8fd000105b69eff05b69f80033ba5810494c4cc0b7d3ffefe071ffeff5ba580070196df00013ffefd3ffefe031ffeff03a0ffc10101dfffdf01dfffe0030196df2195e0050ee9bf00012fa0f1000102a5a3f700012fa0f1000102a5a3f702d4c4ea050184dadf000105b69eff05b69f80036ba59f04c4c4ea0907ffdf37ff800901888f1988900903df8d0001158cdf0001158cdf158ce00326999f000101aaa4d100016ebeaf04f4a0b0016ebeaf6ebeb00301aaa4d10298e3820504d8fd0001029dbbff029dbc8003158cdf02dddee20101c48aaf01c48ab00326999f01eaa3d0093ce69d788c9e0701ccaf0eb3ae09018cb107c08009).1
set_option maxHeartbeats 0 in
theorem good64 : sharpCheck [([56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],56822), ([131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed64 = true := by decide +kernel

def packed65 : SharpCert := (decodeCert 64 15242 0x104d9ff00013ba5ff00010181000132cebf0001018132cfc20504d8fd0997a40104d8fd04d8fe033ba5ff408080070ffeff00013ba5ff000101c08299000102eacfe7000101c0829904aad2820504d8fd18eed6013ba5ff02808198070ffeff4ba580052fff00013ba5ff000101c08299000101c0829901c0829a0304d8fd09c9c4013ba5ff028081980710aeff4bd5800501b28f000138f9bd08d0f99c0138f9bd38f9be033ffefd78f8bc0511e18f11e1900301cabf00013ba5ff000104aad28104aad2820304d8fd2db1ff013ba5ff3ffefe0513abcf4ed1d00501feaf000132cfc1000104fff5ef04fff5f0033ffefd72cec0050ffeff6cda830103accf018decf30101feaf15aa80070ab4ff01abb288011fdeff1fdf80031fff000131eee700010180809d00010180809d0180809e030db2b9000132cebf000104d9ff00010db2b913f3aa0137a8bf44dafa053ba581000103c0e7e700016a9183000102bce8ad000144fef5000107f7ef000102d5a7ff00010288b19700010288b1970288b1980303a29ee505aacffe0501a6cfff0495fc8901018480910001068b84ff00010a89ffff00010dd59bdf000106c08089bf06c08089c0030184bbb6bf0184bbb6c0030dd59bdf0dd59be00328c4d49f3699f0800502aad09112bfd592070e90ed01ddb4e70131eee7000106cdffff000105a697e7000103a6f9b107fbe8f801068ceecd15a7ffe809028080990ef4d082177d00010389d7b3000101e5afff000104aaf8eb00010389d7b3099a80a00707df000102d5a7ff000102d5a09d000106c4e08106c4e0820302d5a09d03c997c10302d5afdf05aacffe0501a6cfff00010890809b0890809c0303fbffdf03fbffe00301848685000107b4d09f00012c8fefff2c8ff0800307b4d09f07b4d0a00302d5afdf208e89c9013699efff3699f0800302aad6850cb4d686070e8af905d18fa001058e90df058e90e00331eee70001099a809f000114a399c50001018688c1c5018688c1c6031897feb9000103bbe8f18700010bbc848fc700010df0c0bfff19acc4cfc80514c3d6cef71d9ae589c20103bbe8f18719bb88d1af0507e897ffff0ba480f188050fe8809f3ca398a00705bfffc70fe08eb205028081970ac9d894111ffeff02d1ef80110196df000172cebf00010889dd990ca5f5dc010e8b8511e08fa00102b1eff30ac9d894072195df0193e4a005088897000101c3ffe70001018db2d70001148d87bf148d87c003019becb703ed9ef80715e9fd7f87f619).1
set_option maxHeartbeats 0 in
theorem good65 : sharpCheck [] 64 [15241, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 15242 packed65 = true := by decide +kernel

def packed66 : SharpCert := (decodeCert 64 131072 0x117fc8bdf000101d0b1bf00010ad6dedf000110c1ceb900014399c7000117fc8bdf000101d0b1bf0bc4b1f3010ad6dedf35a884820b20db9f00010ad6dedf00010ad6dedf0ad6dee00320db9f0af7ba800507f7a0df00010ad6dedf00010ad6dedf0ad6dee0030897fbff12eedae00547b700010ad6dedf00010ad6dedf0ad6dee0030898c3b712efa298056fcfbf0001098892f7098892f80302f7d28700014399c7000124a39bff00014399c7000124a39bff24e6b5c80520db9f0001018081bbf7018081bbf80320db9f20dba00307f7a0df26eb9df201018081bbf7018081bbf8030897fbff0897fc800347b72ddbaefb01018081bbf7018081bbf8030898c3b70898c3b80303e7a1c730e69ac80d02e696ff000135a88481000121df9adf000135a8848157879ee20520db9f17f0a8950120db9f20dba0030bdf89df0001068080a087000117e8add081000107efffffff558e8ea88d01068080a08725d8adf08a0701dfffe3f707e08084800520db9f05db81f397010bdf89df10eff4e00502e696ff448e80820933cd15b79692010bffe4ff0001068080a087000117e8add081000107efffffff55a4c29dc401068080a08725d8adf08a0701dfffe3f707e0808480050bffe4ff0bffe5800302e6cacd0ee6afce050199fcb1000117fc8bdf000101d0b1bf00010ad6dedf00011edda6a700013be0f89f000117fc8bdf000101d0b1bf24f09ef9010ad6dedf7ee1bac80b0897fbff129efbf7010ad6dedf0001068080a087068080a0880301dfffe3f701dfffe3f8030897fbff12eedae0057096f70001068080a087068080a0880301dfffe3f701dfffe3f803098892f7098892f80302f7d287000109f7a7ff000116878887000109f7a7ff0001168788871ffeb088055bde9ff70001718ba883718ba884035bde9ff75bde9ff80324a39bff048fdcd282010697d2affd2cba8ca3e5010697d2affd0697d2affe030fd8f5d1c12190f2a7d0010697d2affd36e694f194010fd8f5d1c115f0c881c005088fb7febf000101b08fffffff01b090808080036feee0df67bec8e6b2010ee091a39f2dd08084800b0bffe4ff01abffd1800b02e696ff0001018dc7b6c7018dc7b6c803019aafff34a3c880110fd1fd00011a8fd6e7000116d6c3df00015b9b86af5b9b86b00330e69ac730e69ac80302e696ff000165ed9ae165ed9ae20333cd14bdd7b9010199fcb100017084c09f7084c0a0030fd1fd34f6b3c60d3bae8100010ca7909f00014ae08ec100010ca7909f57879ee20520db9f01e7f880a60141c49bbd41c49bbe03019ebbc8b9019ebbc8ba0320db9f20dba00307f7a0df000157879ee10001068080a087000106f0f3ac9f000106f0f3ac9f06f0f3aca003068080a0870cf0f3cca80501dfffe3f707e0808480050897fbff5f9f9ae20547b7000103f3dca3bf03f3dca3c003068080a087068080a0880301dfffe3f703d7b1a0eb030898c3b70898c3b80307e7e8c7000101b08097ff01b0809880030fd1fd3dd5c3b70167979cdf67979ce0033bae811cf2bca00f34bedf00017a87fb837a87fb84031c80c8fb1c87aceb0320db9f00010ffdcc870ffdcc880301d08297ef01d08297f00320db9f1acaebc4030fdfd0df000139f9d3ef019390bf960139f9d3ef39f9d3f00301a688efff01e082c3f0050fd1fd01bbb798ec016fece110ffeae00903eb999f000135a88481000140bbdca1000149f79ff749f79ff80360e0bffd000101aad7dff501aad7dff60335a8848101d6c4a0a20720db9f0b9cb6f20114caa8df4a938882070394d6fd2fe4f28d014da7deff4da7df8003298100016f87a2e16f87a2e20307f7f7ff449b988025).1
set_option maxHeartbeats 0 in
theorem good66 : sharpCheck [] 64 [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed66 = true := by decide +kernel

def packed67 : SharpCert := (decodeCert 64 243872 0x14ba4ff00014ba4ff4ba580032fff00014bd4ff4bd5800301b28f000103c8ef1493c00105aaff05ab80030ab4ff03c5d4011fff000141f9ff00014080f9000104d9ff000144daf944dafa033ba581000101a6cfff000101848091000102aad09102aad092030e90ed00016ff58500010181faf900010af1a3830af1a3840302fffcfb02fffcfc0304d9ff00012fb2c1000102cabbe10001018eb0ff00010fdfd0df0aa099c501018eb0ff10ee81e0050bf19f910ebbede8050284daed04fec992073ba58104ead0820f0ffffd000102d5afdf000102d5afdf02d5afe00304facfff07cfffe0052fff05a4ba860101b28f00010fdfd0df31fae0ae01018eb0ff2bc8b4b4010db8a7c31ea6a9a407018ad9cb028bb7950303c8ef0001049bff9f049bffa00302d59fff0001049bff9f00010199fcb10001019aafff019ab08003018eb0ff00010199fcb10001019aafff019ab08003018eb0ff02a8adb205049bff9f06c4acd20702d59fff06f19fa00507f7000106f19f9f06f19fa00307f707f80302b5bc97000102d59fff000105aab09f05aab0a00302d59fff02d5a0800302b5c48f058ae49005059fe6cf0aaacae0090ad4ff01e1f9fa130196df019dfbd3012fff01848e8f0110e6df1196e0050186e100010181faf9000104d9ff00014ba4ff04e4c1830104facfff04fad080032fff039ed9cf0101b28f01e6f0db0103c8ef00010199fcb10001019aafff019ab0800305aab09f000133cd00010199fcb124dfa6f201019aafff05a991d30305aab09f06c4e0a00702d5a7f702b2c0e40107ffd89707ffd8980307d5a2e710eef7b2090cf2c101e497bc0f05e385000163a5c763a5c803019eaf000101eb98f101eb98f20307efe76cb3e017).1
set_option maxHeartbeats 0 in
theorem good67 : sharpCheck [] 64 [243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 243872 packed67 = true := by decide +kernel

def packed68 : SharpCert := (decodeCert 64 16382 0x12fff000101b28f000103c8ef000105aaff05ab80030ab4ff00011fff00010ffffd00010ffffd0ffffe032fff000110affd10affe0301b28f000103c8ef00010ffffd0ffffe0305aaff05ab80030ab4ff03efe7011fff1ffffe0d0196df00012fff00010fcfff00010ffffd0ffffe032fff000110affd10affe030fcfff108080050196df1196e00706e9e700010ad4ff00013ba5813ba5820315aafd6fad9c0115aafd15aafe030ad4ff22edb3050196df08a5a8e70101ae948101ae9482031ffffd288780030196df0196e00306e9e712d5c807019eaf000102bdf1000102bdf102bdf2030da28d00010da28d0da28e031fff32b7c5010ffffd6db9f0010ffffd0ffffe0302bdf100012e948500017ffffb00011ae1ed000163a485000113e5f900017e85f3000113e5f90191ebee0501ae948102bffff0090ffffd000103b0c3bf03b0c3c0030691ebdf0691ebe00301be93ff01be94800302bdf101c0d1f2090da28d4ed8f6fc0101ae948101fded9d031fdffd2e85c5031fff1ffffe090880c71cb3ee010dc28d2b84ec0101ce93ff01ce9480030880c715c2d605019eaf199ef80b06e19728e2fc014101b1839f016e95896e958a033ffef700011ad78adf1ad78ae0030fbfd0811394b5bc03413fffba051fffbb1ffffe0510808f10809003018ecf0002fd9f00015ba4ff00010286809f028680a003048bebbf048bebc00372eeff3ab0b1010286809f000107ffd09f05f7ece9b1970107ffd09f11f5b7fb030286809f0a85d0c00504fedabf0784dae0055ba4ff01ce9480050196df5be9b50101cfaadf01cfaae00312f59f6fb1800703f3ff000700011ad78adf00011ad78adf1ad78ae0030ff7d0872acedae80506fff92f80821d).1
set_option maxHeartbeats 0 in
theorem good68 : sharpCheck [([131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072), ([243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],243872)] 64 [16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 16382 packed68 = true := by decide +kernel

def packed69 : SharpCert := (decodeCert 64 131072 0x1018cb181000121e5d500014cb283000114e5c714e5c80311ea8719bed60111ea8711ea880321e5d500014cb283018081e2073ffefd01ae96d80715a9ff000101ae96d7000106aee7df06aee7e00302a6b89f02a6b8a00311ea8702df9c97014a8cd1000102d2ddad9f0a8987c3f00102d59fdeff02d59fdf800304a3d4d2ff05a0dafca6011ca39492ff1ca39493800302d2ddad9f0893f2d8ef057ef8dfff03d1d68da00506aee7df17f5e3be034a8cd104fe8ec30301dcabcd00012bc5b7e72bc5b7e80305aade977edce0870108d59fff0dfffe980511ea8702b8a2a8076e97d9000101dcabd08701dcabd0880301dfffe3f701dfffe3f80315aadc9f15aadca00309d5a1e10bc6bcde033ffefd01c080e00715a9ff01c3c0d8050ad4ff000114e5c70001018497ff0001018497ff01849880030291d2d734b7820114e5c703aad0a00711ea8700014a8cd10001018497ff01849880034a8cd101ccb7c10301dcabcd0001018497ff01d6f0d701018497ff01849880034a8cd1000102d5afdf02d5afe003018497ff000102d5afdf04ae8eeb0102d5a09d02d5a09e0302d5afdf038a99af03018497ff03d9c7e0054a8cd101cea4d20501dcabcd03aad0a00711ea8702b8a2a80721e5d5000102a6b89f02a6b8a00333cfdd33cfde03018cb083000129b683ff000148ebff000129b683ff29fef080050ac0a6ff000129b683ff29b68480030ac0a6ff0ac0a7800305cfd6fd000120f4d88f000134bf96ff00017ec0a4877ec0a4880305cfd6fd5b83c68e070faffe8348f68082097d000104ffb9b5000124b6cac9000104ffb9b529b6848005108ffdfd000145f48ed912e7d101158fb7b35b83c68e0507effea100014ecbafff00010283adabff3094b8a4011fbf8fef00011fffdf000107efe0809f07f08080800506aa98f7e106aa98f7e2036af3c48d01b0f194850321bdc48f000107b6c9ffff07b6ca80800341b6809f04889dd8ad0b07c080df24bfb6b6091ffeff03988a9b0d07aaed04f8dbd50102a6b89f02a6b8a00301e7aacd01e7aace0310d59101c4b0820b).1
set_option maxHeartbeats 0 in
theorem good69 : sharpCheck [] 64 [131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed69 = true := by decide +kernel

def packed70 : SharpCert := (decodeCert 64 131072 0x102ccff00017d7e031db1ff1db2800302ccff02cd800310809f000102ccff000104e6e104e6e2031db2fd000104e6e1000102a5d6bb02a5d6bc0325d6dd25d6de036d94bf6d94c0034e84bf4e84c00304e6e107ec95031db2fd2299e00502ccff1ffffe054100012299df2299e00302ccff1ce8f60104e6e116f981014e84bf018df7c80125d6dd00010afae7c70afae7c80309e082870fbd89b2010afae7c700014badbb9f4badbba00303e69fbddf03e69fbde00309e0828714dae9d0050bb4d0fd1594d3860502a5d6bb0697b0b20325d6dd25d6de036d94bf0192eb9e054e84bf70e6a60304e6e152eba2051db2fd60d99b0125d6dd000103b4d2e5000114dae9cf14dae9d00307fffe9707fffe980303b4d2e504c1c6aa0302a5d6bb05daa9a20525d6dd25d6de036d94bf0192eb9e054e84bf000117fffc9f17fffca00303b4d2df03b4d2e0030486c69f069fe2ec0304e6e100011bb4ceff1bb4cf8003048bad81048bad82031db2fd799fe80702ccff24e6e0074102cdc2050fffdd12cda007038fdf000104e6e11386a20104e6e104e6e2037d00013b979d00016d94bf6d94c00312eda112eda2033b979d3b979e0304e6e106e4b20112eda100010198a3cd0198a3ce0302a5d6bb02a5d6bc0325d6dd25d6de036d94bf6d94c00312eda112eda2033b979d32ea810125d6dd000112ccffaf459c920112ccffaf12ccffb0030bb4d0fd1e81d0ae0502a5d6bb03dbddcc0325d6dd25d6de036d94bf0192eb9e0512eda1000102cbad9f02cbada0036d94bf04d6cc810112eda1018081e2053b979d62d5a10504e6e152eba2077d3ffefe071ffeff24e6e00710809f0001028dea9f000112ccffaf000106a4bfdf000106a4bfdf06a4bfe003028dea9f000112ccffaf1affa9b0070bb4d0fd208fbace0702a5d6bb0493fba80325d6dd25d6de036d94bf018d81b8034e84bf4e84c00324e6df000108b2a9ff01e291ba0102cd81a700015fb4cdf7000105a885c5c705a885c5c80357fadabf13a1ddec8101068080a087068080a0880301d580b8cf04bdceebe0050affaba76ab3f9a0051fdffbff2adfa7a80741000102cd81a700016ab3f99f6ab3f9a0031fdffcc122acfdea050fffdd70968007038fdf26a9ca0504efff1acd8009).1
set_option maxHeartbeats 0 in
theorem good70 : sharpCheck [] 64 [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed70 = true := by decide +kernel

def packed71 : SharpCert := (decodeCert 64 8808 0x103b4d103b4d20302a5d502a5d60312bb0001479f000105938700010fffdd0fffde03038fdf04aae401038fdf038fe00304efff07ffe00503b4d1000110809f000102ccff02cd800341000102ccff02cd80034142030fffdd1080a005038fdf00014104fefa014142030fffdd1080a005038fdf05cecd0304efff0003b4d11bb4d20902a5d508e2c40512bb05ece40746e9000104e79d04e79e030185c5000110809f00014100011ffffd1ffffe034142030fffdd1080a00507ffdf1880800504e79d000102b2c8df00010fdc84b7000107b68193ff07b681948003449b9bb7449b9bb80304fdb8a714d9bce00562ffbd0395c89e050185c508f18a0546e9029a83054cb300010be59100010be5910be5920304efff000107aaed00010be591000107aaed00010be5911390800504efff18808007479f00010ad4ff0ad5800317ffff18808003479f47a30306b8e117d5940918fd00010ad4ff0ad5800307aaed000107aaed07aaee0308d5b100010ad4ff000115aafd15aafe030ad4ff16cf9e034100010ad4ff000121e5d50001018cb08301ae95da0515aafd000101ae95d959bae8014a8cd100012fff30800304a3d4a2ff04a3d4a3800302d2ddad9f01a4a189910102d59fdeff0db9ebade1012fff0b88e1f7cd0106f6b1d09f09cbd1dfa0077ef8dfff03d1d68da00506aee7df06aee7e0034a8cd1029ba5d20301ee95d502b8a2a80501ae95d901ae95da0315aafd01c3c0d8050ad4ff25bc9905410ad5c20507aaab00011ffffd1ffffe034102f5cbb10141420307aaab07aaee0508d5b11ad5a00907ffdf000798ff1f9980092297029a9a0b).1
set_option maxHeartbeats 0 in
theorem good71 : sharpCheck [([131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072), ([131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8808 packed71 = true := by decide +kernel

def packed72 : SharpCert := (decodeCert 64 131072 0x16886b700016886b76886b80376a5c7000102bab7ff00016886b700016886b76886b80376a5c70498e4800725d49f000169a19f13f6820132c3ff000102bab7ff00016886b7000169a19f000169a19f69a1a00302ecfbff00016886b704bea3d80776a5c700012dd2cf0001019be59f000102bab7ff08f380e8016886b7000108a5e0d708a5e0d80303d69d9f000109cfccbb11f1fa990110828312fedad3010bfbfdf715dbccb8076886b704bea3d80576a5c705e29bf00b25d49f05f0d7e10d30b1df02a7dccc0125d49f00010498e3fb1bb68ad80125d49f04beb89c0530b1df568680053bfb8d000102ecfbff000101deabff00010db7e58f00010483efef000103b1b4bbff01dfbcaa930103b1b4bbff03b1b4bc800302cecbe48702dfb8959be50101dfffe3f707e0808480071bfbfbff1bfbfc800301deabff139a81800725d49f000105bfd78700010697f09700010697f0970697f0980305bfd7870bd7c7a00507f88e870aebb8cc0107f88e8707f88e88030196f3ef000106849afb0ac1bbaa0105bfd78700014ecc869f4ecc86a00303efffbfe703efffbfe803098f81f714d2f3fc0704f0fc9f13bfd5a0096caced05f792f6091dbfcb00012dd2cf000103d69d9f06fd93f5010284809f00010189ea8a8700011e95f70001048fe1a5ff000103b39bd3e700014ce2e69700010f8693ebef00010189ea8a8700011e95f70001048fe1a5ff000103b39bd3e7679fd3cf014ce2e697189ffbebf00d028080e2ff0c8ef29eae01028080e2ff028080e380030b9cff000116fbffffff000101a5bbdefbd701a5bbdefbd803019183bdffff7192f7cfcc0116fbffffff01a7ffbe80800502c080b0808302d6fcb08084050fffcffffb0fffcffffc0302808bffff02fc8aa3810301d9b9ffff04b28586a20104a4ba809f1197e880a0130189ecb90791dcca096e93a504c4aac20f).1
set_option maxHeartbeats 0 in
theorem good72 : sharpCheck [] 64 [131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed72 = true := by decide +kernel

def packed73 : SharpCert := (decodeCert 64 11744 0x10db2ff00010db2ff0db3800319af000119af19b0030293cf00011fff00013693a73693a8037d039ee6030ffeff00017d00013693a7000109ead700013693a73ffe80057d3694a6050ffeff0ffffe050db2ff00017d7e030ffeff00013ffdff3ffe80037d7e030ffeff0fff80030db2ff1db2800519af00017d00013693a73693a8037d7e031db1ff00017d000101a5d68101a5d682033ffdff3ffe80037d0cd181031db1ff1db2fe0519af1dccae070293cf1695e8017d00013693a7000113d4f313d4f40309ead700013693a73ffe80057d3694a6051fdeff1fdffe051fff1fff800b10809f00014693a54693a6030db2ff00010db2ff0db3800319af27ceb90119af1ca5eb030293cf000155f3a555f3a6031fff00011dbfcb00013693a700013bfb8d00011dbfcb00013693a7018fce82070ffffd00011dbfcb00013693a7000105b4c99f05b4c9a0030192818d000129ebd4b529ebd4b60353d2f3029cf5bb050ffffd63d2f2070db2ff000165d48565d48603019db2f901afffab0319af719ac00153dfd576e8fe030293cf05cdd6c10105daabdf05daabe0030192818d0192818e031dbfcb03e6c6840155f3a501f18af0051fff73d2f20f4100011dbfcb00014693a500011dbfcb00014693a563d2f2050db2ff65c0a10119af1aaac20153dfd553dfd6030293cf01d6e7ee010192818d0192818e031dbfcb74ffd00155f3a57ad09c051fff000101deabff000102bab7ff000101deabff0498e480055685ff2c8580010498e3fb0498e3fc035685ff568680030fce85000105b4c99f05b4c9a00365d4856af6aa032cad87000102ecfbff03e881d10101deabff0e95b1a60103fbffdf19cb82cc0101deabff05daabe00565d4851bbbc9b0012cad8705dda98e091dbfcb000103d69d9f00010890809b0890809c0303fbffdf03fbffe003038decd906e489fa055693a503e480800d4173d3b40f0fffdd2080a00d029de732b38e011db1ff00013ffefd3ffefe031db1ff1db2800302ccff000153d2f3000153d2f359b7e7037d000113d4f301c3d1820106ecaced06ecacee0313d4f343a8f1033ffdff00010ae5aed304c1b6b601079a9da111ffcbf6057d53d3f2071db1ff02a8e0c90102ccff73d2f20910809f00010ae5aed302ccd6b80107ca9dbf12afcc9405029de7329d880971f71e9190010da0f90da0fa030ffeff23dcb1013ffefd3ffefe030ffeff0fff80030dccaf139efb0101a5d68101a5d682033ffefd3ffefe031dcbaf1dcbb0030293cf05a7bdba0101a5d68101a5d682033ffefd4da9b1031fdeff1fdf80031fff01afa297010d9ffb00015aabed00010184809105f8ca015aabed01deac800501e5d48102bffff0057d00015aa5f9000101848685000104daa3a504daa3a6035aa5f901deac800565d485000105b4c99f05b4c9a00365d48565d486034081fb000169a19f000125e2bf000125e2bf25e2c00369a19f018f83e005718891000125e2bf25e2c00301daa9b101daa9b20301fbf3ed000103fbffdf03fbffe00301deabff00010db3819100010db381910db38192031accfdc727fffeda0525e2bf06de9da20101daa9b1398e88d8011ccd89b942bfccf00303da9fed0988dbf80701a5d68106da9fa20b3ffefd02bffafa090ffeff000105b4c99f000125e2bf000105b4c99f05daabe00501f5d3ff07aa9da0050fffff0197dada09138fff338f800b7097000153c6a52ca9b80102ccff00012ca9fd000165d78f65d790032ca9fd2ca9fe031dbfcb08cb890149e9c949e9ca033693a7000105b4c99f05b4c9a00365d78f0ca8e6e401069aa0af0784f384032ca9fd12aff8c10153d2f301eae2bb071ffffd019ffcf0091480976a93be0703ffe70007a49f2fa4a015).1
set_option maxHeartbeats 0 in
theorem good73 : sharpCheck [([131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 11744 packed73 = true := by decide +kernel

def packed74 : SharpCert := (decodeCert 64 262112 0x101e28f00010dfdef00011fff00013ba58100013ba5813ba582030ffffd00013ba58100010184dadf00013ba58101bfffe2050ffffd4ba5800501e28f1a84a00111e28d11e28e030dfdef000101bfffe101bfffe2031fdffd1fdffe031fff5ba5800b4100014ba4ff4ba5800301e28f00010dfdef029bcb011fff00010fcc8300013fffe53fffe60344daf908f799013ba58100014c9aff00014c9aff4db7c50310eed7000114e5c700010e90ed00014c9aff00010e90ed00014c9aff5aabee0510eed7000110eed710eed80314e5c70180808e0930b3e105deda0154a6fd00015aabed5aabee0325d49f25d4a0030184dadf0184dae0033ba58102b1ef820d0ffffd000110eed7000114e5c7000102a8f8a102a8f8a20310eed7000110eed710eed80314e5c725d4a0050184dadf000125d49f000105daabdf05daabe00325d49f25d4a0030184dadf01aaaf80053ba581000108c5abb5039681a401048ecca30cd3f7da050ffffd01f5d4800b01e28f00014788a339d4c70125d49f25d4a0034788a34788a40378f7bd03adcb9a0111e28d01d1e1f0070dfdef000102a8f8a1000103b1b3bd03b1b3be0302a8f8a102a8f8a20325d49f00010593f7f700010593f7f70593f7f80303b1b3bd000107fffe9707fffe980303b1b3bd03b1b3be0302a8f8a100011081c7000139d9c4df39d9c4e0031081c71081c80307fffe97000141e9c4bf41e9c4c00305daabdf0deaabc00725d49f0b93f7f80901dfdfdf04aeaca2071fff01afcbfe0f411080c20901969d00010fffff000125d49f25d4a00301bfffe101bfffe2030ffffd000101bfffe104f1b19d010ffffd01cfffe0050fffff3c9ea50541000101cfffdf01cfffe0030fffff1fccfc014c9af31ce2f6b201058e90eb07ed8d93034c9af302ff80fb0325d49f0001018f83df00010bc3f2830bc3f2840307fffe9707fffe9803018f83df02aef9870303ff8d8b1d96ae95010d8e8f830d8e8f84034c9af300010195ff000103fffeb9ff12d1dad881010b8ef7cfff000101ffefb880bf01ffefb880c003028080a9ffbf000101ffefb880bf000113dfaaa3c3bf13dfaaa3c3c003028080a9ffbf03ffefe280800503f3ffbeafff05f3ffe8afc0050195ff04d2eccbd0b70103fffeb9ff0f8ef7a08007028080e2ff1b89fcc6ec0105fdd9c8ff0bfdd9fc800925d49f06808080093fffe503a6a1e101019ffff902d1eef409411080c20501969d1196e0070bc1b700015ba4ff00010184dadf000125d49f05b5c0b40125d49f25d4a0030184dadf01aaaf80053ba58100010aeea3d700010593f7d2a10593f7d2a2032fff00010593f7d2a100010593f7d2a10593f7d2a2032fff0593f882a205018a8dcaef00012fff15a8c090d6012fff308003018a8dcaef018a8dfaf005049df7cad7000106dfdec98700012b9885c5c731f7e48ed00502acfb938f07d580d8d80928d9d3a738f683830301e5d4810cd3f7da051ffffd01dfffe0074100010184dadf0ef6930125d49f25d4a0030184dadf0184dae0035ba5c101e080a20501969d01bcb1bc010bc1b767fd980903a8872080a00f).1
set_option maxHeartbeats 0 in
theorem good74 : sharpCheck [] 64 [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 262112 packed74 = true := by decide +kernel

def packed75 : SharpCert := (decodeCert 64 13184 0x11fff2080030196df00010bc1b700010bc1b70bc1b80303a88700010dfdef00011fff0e9df0054100011fff000101e28f00010dfdef00011fff108080074106c9940501969d00014100010fffff1080800341420301969d0196e0050bc1b7000141000141420301969d000141000141420301969d0196e0050bc1b70cd8980703a8871080a009029de700010ee9bf000141000141420301969d000141000141420301969d0196e0050ee9bf1080a007029de71187a80501e28f000112e9b712e9b80303ffe7000101e28f00010dfdef00011fff00017d7e030ffeff0fff800301e28f00010dfdef00011fff108080070196df00010fffff00017d7e030ffeff0fff80030fffff108080030196df1196e0050bc1b700017d00013ba58100013ba5813ba582037d3ba680051ffeff1ffffe050196df00017d00013ffdff000125d49f01dbbef80125d49f25d4a003018081e101a5d682053ffdff01bfa88c037d3ffefe051ffeff1ffffe050196df0196e0030bc1b70cd8980503a88700029de700013ba5813ba582037d000104d8fd00013ba581000114e5c714e5c803018081e1018081e20304d8fd29d7950104d8fd04d8fe033ba5810187a6b0057d3ffefe071ffeff1ffffe050196df0187f9cf017d0001018081e174b8ed0107fffe9702f4c1a6eb01668fb89f668fb8a00305ffffff0dfffe9805018081e101d69aaf033ffefd01c080e0051ffeff1ffffe050196df05c5ef030ee9bf00016ba59f018fde9203029de717c7a80701e28f00013ba58100014082ef000114e5c714e5c8034082ef4082f00344d7ef000144d7ef44d7f0033ba58101bfffe2071ffffd5ba580050196df00014082ef5887eb0125d49f25d4a0034082ef4082f0037ffcf104a5e2f6011ffffd01dfffe0070196df0196e00312e9b71480980503ffe72880801303fbff059893013ffefd3ffefe031ffeff000102a8f8a1000102a8f8a102a8f8a2030285d3ff04aecca2051bfbff3bfb8005039cff1f998011).1
set_option maxHeartbeats 0 in
theorem good75 : sharpCheck [([262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],262112)] 64 [13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 13184 packed75 = true := by decide +kernel

def packed76 : SharpCert := (decodeCert 64 131072 0x137959f3795a00309eb9f05df95010181c103ebb4fb017f809f7f80a0030181c10181c2033693dd57c593017f809f06dda0d30103b9a9ff000117f88087000107f7f8848707f7f884880303b9a9ff1bb1aa880503cdd2b70786fcb8050181c10aaacaa10103ced3f903ced3fa033693dd01b695c00709eb9f4180c0071ffeff0001019bf9e7000104e48697000107fffe9709aed9e20109dfcebf09dfcec00307fffe97098ed6b40304e486970ce484b005019bf9e706808080057f809f000105d0da91000105d0da9105d0da92030dcfb4bf0bd6b2c40105d0da91000105fe81828705fe8182880301cebeffc502f2cbc6810305d0da911dd4c5f1030dcfb4bf1e98a1ce051ff3df0ddf90d70105d0da910001068080a087068080a0880301ccbfe1c501ccbfe1c60305d0da9121a2c59c030dcfb4bf000101a2fc8987000133cef4ff000101a2fc898701d6cafe880501ff9dff000133cef4ff000101a2fc8987000133cef4ff000101a2fc898701d6cafe880501ff9dff01d8ca9c880748bfe5d5000101d6cafe87000101d6cafe8701d6cafe880301ff9dff000104a7b683ff04a7b684800301d6cafe87000104a7b683ff0189a7aeb60104a7b683ff04a7b684800301d6cafe8705fe8182880501ff9dff01d8ca9c880548bfe5d502a18a81de070197a08ac10384db97a0091ff3df20d1c0d707069ffbff0dcd9a92010dcfb4bf000104daf3f981000110fffd10fffe0304daf3f98104daf3f9820301a2fc8987000110fffd10fffe0304daf3f981000110fffd000110fffd10fffe0304daf3f98104db84f9800501a2fc898705fdf0828a054abf83d5000110fffd00010887fbf7dd0887fbf7de0307fbf7df07fbf7e00310fffd10fffe0305fdf0828916a0ddc8eb014abf83d506c8c085de070197a08ac107dfcf90a2091ff3df000101a4fba787000104db84f8ff04db84f9800301a4fba7870399f7d6cb0348bfe5d50001068080a0875ac8ebd7b30148bfe5d506c8c085de050197bffea10384fb8b8007069ffbff24819abc0718df80bf32befef20b60ffbf02fbf9c80717ffff56defc07).1
set_option maxHeartbeats 0 in
theorem good76 : sharpCheck [] 64 [131071, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed76 = true := by decide +kernel

def packed77 : SharpCert := (decodeCert 64 150344 0x135e70782da0135e735e80309b5b700010181c10181c2033693dd3693de0335e707d2ee010181c10181c2033693dd000103aebf019cb4920103b9a9ff03b9aa800303aebf03aef8dc0303caa3f703cdd2b8050181c1000103aebf03aec00303cba5b903cba5ba033693dd3795a00535e736c9c60509b5b714b182051ffeff4cabd70137959f000107fc9700010ab2cbe70ab2cbe80307fc9707fc980303b1ade709e2aeb80107fc97159fbbf101189fefff189ff0800303b1ade703b9aa800503cdd2b70786fcb80737959f3e9ada0335e70001029afa8703e3c2b10107fc97000111d884870001148fa49f148fa4a00311d884871d9081db0307fc9711e080a00503b4dca700010dcfb4bf00010dcfb4bf0dcfb4c00306bfefdf00010dcfb4bf0dcfb4c00306bfefdf06bfefe00311d88487000105d0da91000107ccc081cd07ccc081ce0305d0da9105d0da9203148fa49f0affba8bf501019ddffaa102ffe5cd890311d884872bb882ba0707fc9700010dcfb4bf000101e1df8e9701e1df8e980306bfefdf06c8b4cbc90111e0809f25efa4c00703b4dca729a480e80b01afa9ef07dfdda20106c0a3a7000105fe818287000105fe81828705fe818288034abf83d506a2b5b5c6010197a08ac107dfe090a00706c0a3a716bf88ea0316c3d2ef1d83f69805029afa870786fcb80937cb8702d2c5900509b4b90001029afa8700010dcfb4bf0dcfb4c00306bfefdf00010dcfb4bf00010dcfb4bf0dcfb4c00306bfefdf148fa4a00511d88487000107f7f7d48707f7f7d488030786fcb71f9ef0a00740ffc102dbf9ca057d000113a08ed113a08ed20306bfefdf000106bfefdf06bfefe00311d88487000106c8c085dd000113bfd8d8ff000113f3e6a68713f3e6a688031ec7ffc5dd3287d89ede0501afb7fea907f7f884880507fc97000107f880809f07f88080a00306ff809f1f9ef0a0090181c1000118e0828118e08282033ffefd52d9cc051ffeff60ffc00b16e9b740d3d809).1
set_option maxHeartbeats 0 in
theorem good77 : sharpCheck [] 64 [150343, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 150344 packed77 = true := by decide +kernel

def packed78 : SharpCert := (decodeCert 64 18794 0x102e99f000101969d00010ee9bf0fffde05038fdf038fe0037097000102e99f03d9b8050196c701e8f501038fdf000101969d00010ee9bf0fffde05038fdf038fe0037097000102e99f00010196df00010ee9bf000141000102acff00011fff02cd800541420301969d00010ee9bf1080a007038fdf00011fff2080030196df00010ee9bf00010dfdef00011fff0e9df0054100011fff00010dfdef00011fff0e9df0054120c20501969d0001410380820141420301969d0196e0050ee9bf1080a007038fdf139080077097000111f99f000111f99f11f9a003709712e9b80502e99f16e9b80b0196c707ffe009018f89000104efff000101969d00010ee9bf0fffde05038fdf00010ee9bf0ee9c003038fdf06f6bf0304efff07ffe005018f8905ff8a050286f500010ee9bf0ee9c00306e99706e998030196c700010ee9bf0ee9c00306e99700010196df00010196df0196e0030ee9bf000141000109b4b909b4ba031ffffd1ffffe0341420301969d000141000109b4b909b4ba031ffffd1ffffe0341420301969d0196e0050ee9bf1080a00706e99716e9b8070196c707ffe0050395ff04acc80565ff000103d9b700014142030fffdd0fffde03038fdf00014100014142030fffdd1080a005038fdf038fe00303d9b706e998050196c700014142030fffdd0fffde03038fdf00014100014142030fffdd1080a005038fdf038fe00303d9b700017d7e031ffeff1fff800310809f000135e735e80309b4b9000135e7000135e735e80309b4b909eaa2051ffffd29b4b80541000135e735e80329b4b7000135e7000135e735e80309b4b9000135e7000103aebf03aec00302cba3d702cba3d80301b695bf01b695c00335e70291a80309b4b909eaa2051ffffd29eaa0074129b4fa050fffdd1080a005038fdf00017d000109b4b929ebcf0136c9c536c9c60309b4b909b4ba037d09b5b8051ffeff1ffffe0510809f000129b4b7000105ffffff068080800301dfffdf01dfffe0034101a0deca0101e080a101e080a2030fffdd39b4d807038fdf1390800503d9b716e9b8070196c707ffe00703fbff08ec800764e303d8ac010382f30382f40303e6a300014100014142030fffdd1080a0050382f3000110809f14f0e401411aadd10109b4b909b4ba031ffffd1ffffe034142030fffdd1080a0050382f31383940503e6a306e998050196c700014100014142030fffdd1080a0050382f3000110809f11dee80141000101bfffe101bfffe2031ffffd1ffffe034142030fffdd1080a0050382f31383940503e6a3000109b4b909b4ba037d7e030c8bcf00017d000109b4b956b6e30136c9c536c9c60309b4b909b4ba037d09b5b8050c8bcf0c8cce0513f3af1fff800510809f000115c18715c1880313f3af000102cba3d702cba3d80301b6cba701b6cba80309b4b9000101bfffe101bfffe2030c8ccd000107fffe976db2f6d10107fffe9712bdf2b50305ffffff0dfffe980501cc8caf01ec95aa0313f3af29b4b8074118a9a40101b6cba701b6cba80315c18700010dfffe970dfffe980301cc8caf01cc8cb00313f3f129b4fa050fffdd23f3d0070382f3000109b5b7000136c9c50001018081e1000102cba3d727c295fd01018081e103cba5ba0536c9c501b6cba80509b5b73ffefe051ffeff05a7cd0101dfffdf01dfffe0031383933cb7cc0703e6a31bb794070196c707ffe00704e0e309ddd0076a9b00010ee9bf000141420301969d000141420301969d01969e030ee9bf0fffde0506e997000109b4b909b4ba037d7e031ffeff1fff80030196df028c980109b4b909b4ba037d7e031ffeff1fff80030196df0196e0030ee9bf000131f0c731f0c80309b4b9000131f0c701a797d10131f0c731f0c80309b4b93ba582051ffffd2ffbe00541000131f0c731f0c80329b4b701e8d8b7015ba4ff5ba580034129b4fa0501969d3da5dd01412d9fbb0101969d1289ee050ee9bf18e0960706e99716e9b8070196c700013ba5813ba582037d7e031ffeff1fff80030196df00013ffdff3ffe80037d7e031ffeff1fff80030196df0196e0030ee9bf00013ba58100010184dadf58d3c7d5010184dadf01a09080033ba58101bfffe2051ffffd5ba580054100015ba5c15ba5c20301969d0fedaa010ee9bf1881a80706e99700010184dadf0001048080c29f0ccaa9a88201048080c29f048080c2a00303efffbfe707f0808288050dfffe970dfffe98030184dadf0184dae003728eb701f6e998050196c71880800905caff1cb4a00932ff00017d7e031ffeff1fff800310809f000109eaa1000109eaa109eaa2031ffffd29eaa00541000129ea9f2de7950109eaa1000103b9a9ff00012fff00012fff30800307f7f7d48707f7f884880503b9a9ff08dafa920303cdd2b70786fcb80537959f3795a00309eaa135f0f7031ffffd29eaa0054129eae2050fffdd1080a005038fdf00017d0ef5f6010181c10181c2033ffdff3ffe80037d2ba1c4031ffeff1ffffe0510809f51edb601038fdf1390800503d9b7000196c70005fdff1dfe800b32b12fc79d011eb0b138a6e4033ce30aecfe15).1
set_option maxHeartbeats 0 in
theorem good78 : sharpCheck [([131071, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072), ([150343, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],150344)] 64 [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 18794 packed78 = true := by decide +kernel

def packed79 : SharpCert := (decodeCert 64 262112 0x13d90d3000102e9f89f02e9f8a00301d5aadf01d5aae0030ad4ff0001019fed950001019fed95019fed960325e2bf0001019fed95000106d0918b06d0918c03019fed95019fed960325e2bf01c5cfd60502afcd9f0001019fed95000101b5b38704c19fd30101b5b38701b5b38803019fed9502d5a09e0502d5afdf03f59cf60540d7ff03dbbad001019fed95000106d0918b000106d0918b06d0918c03019fed9507effea20525e2bf000106d0918b000106d0918b06d0918c03019fed95000106d0918b0001108ffdfd559294920106d0918b16e08f8a05019fed9507effea20525e2bf0895e0e20702afcd9f02c0cf940101b5b38779edaec00115aadc8115aadc820301b5b38703b2afe403019fed9500010189a8aee10189a8aee20301b5b3873bd7f1ac01019fed9510eedbc80502d5afdf05aacffe0740d7ff06dba2d10902e9f89f00011affa9af00011eb6d8d700011eb6d8d71eb6d8d8031affa9af39b682880506e09181000101c6abbb8901c6abbb8a03019fed9500011ac7afff000121d2fbff000121d2fbff21d2fc8003379183ff00011ac7afff000121d2fbff000121d2fbff21d2fc8003379183ff73abb0800757c2c3fb000101b0a6c3fb01b0a6c3fc030dee948300013c9aabff0001019cc1dbff01d8dc8880053bcdd99f0001379183ff04a885ac01379183ff379184800357c2c3fb0cc3b2bb010dee948300010593f2fbff0593f2fc8003019cc1dbff019cc1dc80033bcdd99f01d88fb5a0094ac7cedf000105cb83ffff000105cb83ffff05cb8480800357c2c3fb00014dfececfff4dfeced0800306a2c6c3fb06a2c6c3fc030dee948307e7a7d1c601018695a7ff07b6ca80800941b6809f03a0a7b0a01125e2bf000101a0feb19f000105cb83ffff000105cb83ffff05cb8480800301a0feb19f06ec82b1a0054ac7cedf368a8da6a601098ab9ffff0db7e0f29a0341dbe2df02ada1e2e00705da9dbf28ffa7c80b01dfffdf08ffecf60d41000102afcd9f000140d7ff00010895e0e10895e0e20302afcd9f0bd5930105aacffd05aacffe0340d7ff02f0a5a00502e9f89f000139b6828739b682880308a5e0d700010d80ebdf01fc91beaf010d80ebdf0d80ebe00301dec5949f0001268689ffff26868a80800341dbe2df02ada1e2e00705da9dbf0dfffe980501e080a107ba9de2090fffdd57e5f409).1
set_option maxHeartbeats 0 in
theorem good79 : sharpCheck [] 64 [262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 262112 packed79 = true := by decide +kernel

def packed80 : SharpCert := (decodeCert 64 1048574 0x11f988d000105f300015aa2f900011f988d000105f300015aa2f979c0fc0710f1d700015aa2f9000105f300015aa2f95aa8ee0510f1d76b94d20514e5c7000164e88300011f988d000105f300015aa2f9000103d69d9f000164e88300011f988d000104da9db104da9db20305f3000104daa3a504daa3a6035aa2f905b4c6a00b10f1d7000105f300015aa2f900010cfffe890cfffe8a0305f300010d8083fd0d8083fe035aa2f90480e4910510f1d76b9ac60714e5c7028480a00d30b3e1000125d79f02c4b5a50125d79f25d7a00330b3e1568b82054fcdff00017191913799b60101fbf3ed000164e88300011f988d000104da9db104da9db2035aa8ed000105a2c2cf01a786e80101daa9b103bacde20101daa9b101daa9b20301fbf3ed01e380aa010c8bfffb0c8bfffc0364e883138882e4011f988d00011cfffc911cfffc92035aa8ed0ad788f00d10f1d70001719191000102fff3ff00011cfffc911cfffc92036b9ac504dc9fd80714e5c7000105a2c2cf7ce0930169989f13aaa8ae0108a5e0d708a5e0d80369989f04e681bb03719191000108a5e0d700010182ebc2870182ebc2880308a5e0d708a5e0d80301daa9b10a808a8a0501fbf3ed09f48ef401108283000102ecae839d00012fff308003048080929f00012fff42e1bebb012fff308003048080929f048080c2a00502ecae839d06ecae95be0565fac100012fff308003048080929f00012fff01debbabc6012fff308003048080929f048080c2a00502ed93fddf06ed949080050182dbc08303efefbde4071082830ab4f582030bfbfdf70c8bfffc0564e88300012fff308003048080929f04808092a00302ed93fddf058bee87b3030182ebc28701efc58583030ce0e5fb21a4eca9031f988d000165fac165fac20308b8ebff00010187b2d491018febc092050180808d0afce0900f30b3e1039feaa5014fcdff05f18782133ffdff02df97fe11).1
set_option maxHeartbeats 0 in
theorem good80 : sharpCheck [] 64 [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1048574 packed80 = true := by decide +kernel

def packed81 : SharpCert := (decodeCert 64 524288 0x17ffffb000114e5c7000110f1d7000114e5c725d7a00530b3e10001018fcbff01d4e5aa077d000114e5c7000110f1d7000114e5c725d7a00530b3e100010fcc83000114e5c7000114e5c714e5c8033fffe554e5ae054081fb5f82d10110f1d7000114e5c7000179c0fb000179c0fb79c0fc0310f1d7000110f1d710f1d80314e5c7019f989c0730b3e1000130b3e130b3e2030fcc83000114e5c7000110f1d7000110f1d710f1d80314e5c725d7a0053fffe554e5ae054081fb01a5d9820b3ffdff007d01d4e6a80d0ffeff000114e5c7000114e5c714e5c80301bfffe1000105b4c69f05b4c6a00310f1d70289f8e00110f1d710f1d80314e5c7000105b4c69f000105bfd78705bfd7880308a5e0d7000108a5e0d708a5e0d80305b4c69f0ddaa6f80510f1d706b9a6a70114e5c705da9dc00701bfffe101e5d782077d000105b4c69f05b4c6a00310f1d742a4e80105daa8df05daa8e00310f1d710f1d80314e5c7000105b4c69f039ac2d40107fffe9707fffe980325e2bf000107fffe9725f4cae00125e2bf08a5e0d80505b4c69f05daa8e00510f1d704dbf7a50107fffe9707fffe980305eb9ab706bbaaa40314e5c705da9dc007018081e100016ab2d7ff6ab2d8800317fffc9f17fffca00325e2bf000118a5dedf18a5dee00306da9fa10786d3e8053ffefd01e5d880090ffeff01e4e5a8090dccaf000114e5c7000110f1d737eef40110f1d710f1d80314e5c725d7a00501bfffe1000104a5edbf00010ac0a6ff000172ebc3ff72ebc480030ac0a6ff0ac0a7800304a5edbf0ee694c00510d9e7c114ffd582057d00010ee694bf0ee694c0030999e7df00016ab2d7ff0001068080a087068080a088036d949ff700011eecd3ffff1eecd480800308b8ebff04beeadfde011ef58cebff1ef58cec80036ab2d7ff01e7eebcc60717fffc9f0182b2d4a00507c080df10d9e8c0051dcbaf01f2b1d8090293cf000125d79f25d7a00301dfdfdf01dfdfe0031fff019ffffa0d).1
set_option maxHeartbeats 0 in
theorem good81 : sharpCheck [([1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1048574)] 64 [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed81 = true := by decide +kernel

def packed82 : SharpCert := (decodeCert 64 13184 0x155a7000102d2cf00010f000105ada9000155a7000102d2cf00010f08d5b20903fff700010be7000103f3ff000102ef8d000105ada9000155a7000102d2cf00010f000104bb9d000102ef8d000105ada9000105ada905adaa0355a7000102d2cf00010f0fffde0d03fff700010be7000103f3ff13c4a01107000107080303aba701e0ac0107ffdf07ffe00303abaf03abb0032e95000108d5b1000108d5b108d5b20307ffdf000107aaed000108d5b100010ad4ff0ad580034100010ad4ff0ad5800341420307aaab000141000141420307aaab07aaee0508d5b11080a00707ffdf1880800703d9c514aed80722b900014142030fffdd0fffde0307ffdf07ffe00303fbff03fc80030186ff000110809f00011ffffd1ffffe034100012fd69700012fd6972fd698037ebfc101ae95da051ffffd36bcf9034142030fffdd1080a00507ffdf188080050582ff0c92da0352d700014100014142030fffdd1080a00507ffdf19ffb4017d00014cb2834cb284033ffdff00014cb283000133cfdd0180fb0133cfdd33cfde034cb283018081e2053ffdff018cb084057d3ffefe051ffeff1ffffe0510809f000101bcb0a101bcb0a20307ffdf1880800505d5d70dd5b80504cf00010293cf00011fff00010dccaf00010293cf00011fff108080070cd89700010cd8970cd8980303a88700010293cf00011fff00010dccaf00010293cf00011fff108080074100010dccaf00010293cf00011fff00010ffffd0ffffe030dccaf02cdd6011dccad1dccae030293cf00011fdffd1fdffe031fff10808007411080c2090cd7d50efdf901414fd4cd0101e5d78101e5d782031ffffd1ffffe034142030cd7d50cd8980503a88712b3f00b03fff700011480971480980303ffe70001018081e1018081e2033ffefd3ffefe030ffeff0fff80030dccaf000114e5c714e5c803018081e1018081e2033ffefd018498d7031dcbaf1dcbb0030293cf00013ffefd3ffefe031fdeff1fdf80031fff000cd8976cc0ea0125d79f05d2a7af0105b4c69f05b4c6a00325d79f04d8eba003018081e1079fc3e90106da9fa106da9fa2033ffefd01e5d880072cd797498ead0303a887000179c0fb000179c0fb79c0fc0310f1d7000114e5c7000164e883000179c0fb000103d69d9f000164e883000179c0fb05b4c6a00710f1d70497ce8e0110f1d710f1d80314e5c7028480a00930b3e101f98bb60125d79f25d7a00330b3e150d8b50301bfcc9d038f989c0b07ffdf2bdec90d05daa7208df80f23d700017d7e031ffeff1fff800310809f000140ffc100014bb0c1000121e5d500014bb0c16d96980540ffc1018cb084051ffffd60ffc00541000160ffbf000121e5d500014bb0c1000104c3aaaf000107fc9701b2b1bf0107fc9707fc980304a3d4b104abd0ca0501ee95d505a3c6b10321e5d5000106b3cfdd06b3cfde034bb0c105b0c0c80740ffc100010180ac9bdf000105d884bbdf05d884bbe0035bcb92bf00012fff00012fff30800304d7d89fff00012fff05ba95c9ea012fff30800304d7d89fff04d7d8d080050180ac9bdf2498c686cf010abfd9a1f70abfd9a1f8032fff1dadd1bcb2010abfd9d1f70abfd9d1f80305d884bbdf06f785bba2055bcb92bf06b3cffea00938b088d7000106ec8086f706ec8086f803018dceb8ff03a1f5eff80905f1c08908b7adb3031ffffd01ce95d80941618082050fffdd1080a00507ffdf000111ea8711ea880321e5d51ffcdf014bb0c1358e900104b1c0a704b1c0a80311ea87000107e8828907e8828a0304abd0c909e6c6e90301dcabcd000101c6b9c89701c6b9c898031ba5c5ff1ba5c68003109ff1e7109ff1e80307f881ff000102e485888702e4858888030687fc9712c7e99e0511ea87048f8de50521e5d5000129defc9f000101a6a8b287000101a6a8b28701a6a8b2880301b88091f7000101cebffbff00010887fbf7dd0887fbf7de0307fbf7df07fbf7e00301cebffbff01cebffc800304afc1868707fb98b6f60101b88091f707b68194800729defc9f038887c0a0071e9fefff47feeca00533cfdd0288e38d034bb0c103a2e7af074180bf000104ffb9b5000104ffb9b504ffb9b603108ffdfd0001158fb7b3158fb7b40309bebdf9000101dbf7ae9f000104d7d8cfff04d7d8d0800301dbf7ae9f01dbf7aea00301c5fec1d703a1f5eff80505f1c18724bfb6b60937feff01e695d80905fdff1dfe8007019aff12c0e81f).1
set_option maxHeartbeats 0 in
theorem good82 : sharpCheck [([524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288)] 64 [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 13184 packed82 = true := by decide +kernel

def packed83 : SharpCert := (decodeCert 64 524288 0x167d167d20352eba1000167d100013bfb8d000167d13ce2e00552eba153d2f4050ffffd000167d167d20352eba1000167d11ad09b0167d167d20352eba153d2f4050ffffd62eba0050db2ff00015aa9af5aa9b00325d6dd25d6de036d94bf6d94c00352eba152eba2030ffffd0380b4d20102a5d6bb02a5d6bc0325d6dd25d6de036d94bf6d94c00352eba1000102cbad9f00012df70cce9487012df72df8030dffd09f0dfffe980501bfffe1048bad82050ffffd62eba0050db2ff41adac0519af00016d94bf6d94c00352eba152eba2031db2fd000102cbad9f02cbada0036d94bf0001019a97bf019a97c00307ffd09f07e6d8fa01019a97bf01eeb5920140feacdf40feace00329b5d39f29b5d3a0030ee694bf0ee694c003019a97bf0da3e1ac0307ffd09f0999e7e00503b4d2e50a9df0b90104daebc704daebc8030ee694bf0492f1c6e70165d994b765d994b80304daebc7000103b4d386ff03b4d387800302cbad998702cbad99880375cbe3f7000103b4d386ff749f8480cc010182b3fbfeff0182b3fbff800303b4d386ff03c4d4edd80303c0f8fcff06f5cc8480056ab3ffff01f5fdcb91050ee694bf1497d29405019a97bf000106f5cc83ff06f5cc84800365d994b773eeaac30304daebc7000103b4d386ff03b4d387800302cbad99870584cc8ee30103b4d386ff02f7a4b2c9d40102cbad9987068080a0880501dfffe3f704abacfd80051080abff1dfee5a8050bb4a3851bb4cf860702a5d6bb0dd9f9c20725d6dd00012df765ab96010199e9c70199e9c8032df72df80307ffd09f64ed91010199e9c700014badbe9f000103b4d383ff03b4d38480034badbe9f4badbea00302f5cbc1df0d8ff59b830148ab9bc3ff48ab9bc48003799a94bf04ba9394c0070199e9c703c2fcb6032df7000103c0f8ffff000140feacbeff40feacbf800348ab9bc3ff48ab9bc48003799a94bf04ba9394c0050199e9c7000103b4d383ff0ca6b4b5920103b4d383ff03b4d38480034badbe9f05a599a1f30141b5cfbfff41b5cfc08003048080c29f048080c2a00303efffbfe707f0808288072df703c3eee40507ffd09f0999e7e00705ffffff0dfffe98076d94bf01feb2ed05709e9f01ddb2e00519af1dccae050293cf000167d1000167d167d20352eba10587f20167d100016caced01e2b7bc0125d6dd00010bb4a38500011081c710b3a70114cae88714cae888031081c71081c8032df7000114cae88714cae888031081c712d79a0114dae9cf14dae9d0032df710afc0050bb4a3850bc4d2c60702a5d6bb0dd9f9c20525d6dd25d6de036caced019283cc0567d16d94c00552eba153d2f4051fdffd73b2f2071fff72eba00d).1
set_option maxHeartbeats 0 in
theorem good83 : sharpCheck [] 64 [524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed83 = true := by decide +kernel

def packed84 : SharpCert := (decodeCert 64 131072 0x10db2ff00010db2ff0db3800319af000119af19b0030293cf00011fff000880c72990800102ccff000167d100016caced0184f3b60125d6dd25d6de036caced6cacee0367d16d94c00552eba1000102cbad9f02cbada0036caced0ba9c9cd010bb4d0f70bb4d0f80302cbad9f02cbada0036caced01b0f19c0367d10001038ef0a5000104daebc700010cf284dd00010cf284dd0cf284de0304daebc711ccf0a605069ffbff02eee1f801069ffbff069ffc80031285e2df15f3b3e40104daebc7000134f8f497000134f8f49734f8f4980301dfffe3f70294f8d89005069ffbff3fa7c8e9011285e2df1d80caa807038ef0a5208fbace0902a5d6bb05b4c6e20525d6dd000108a5e0d708a5e0d80305da9dbf0dd6fca0036d94bf0384b09b0552eba101bfffe2071db2fd000106f5cc83ff06f5cc848003018a91aeff018a91af800302ccff73d2f2090880c71daecd050b8fb7000101fa9901fa9a036d94bf000101fa99000147acf9000101dea9c102a5d6bc0523dcc36d94a30123dcc323dcc40301fa9925d6de056d94bf6f8eda0545cba50001038ef09f038ef0a00302cbad9f02cbada0036d94bf000105b4c6e1000129b5d39f29b5d3a0031080abff1080ac800308a5b2df000104e2a5aadf04e2a5aae00305b4c6e10fd790c10525d6dd000145f0a7ff00012df6f697000145f0a7ff73e79e98051ed2cbff00012df6f697000145f0a7ff00012df6f697000145f0a7ff73e79e98051ed2cbff0192b9ea98074badbe9f00012df6f697000145f0a7ff00012df6f697000145f0a7ff73e79e98051ed2cbff00012df6f697000145f0a7ff00012df6f697000145f0a7ff73e79e98051ed2cbff0192b9ea98074badbe9f01dde7a8b80903efffbfe7059feff288092df7000104bbadabff04bbadac80030dffd09f0dfffe98056d94bf06c7b2800745cba501b2dfe6051d9ff90001038ef09f000102cd81a702cd81a8031080abff1080ac800308a5b2df00011080abff1b96e4980108a5b2df18a5dee005038ef09f119388a705049bacff07aa9da005238fff01f38fe00904efff2880800f).1
set_option maxHeartbeats 0 in
theorem good84 : sharpCheck [([524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288)] 64 [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed84 = true := by decide +kernel

def packed85 : SharpCert := (decodeCert 64 37592 0x10b8fb700010880c700010b8fb71390800504efff00010293cf00011fff02b3d0050880c702cfbf010b8fb700011fff00010293cf00011fff02b3d0050880c700010b8fb713b0800704efff188080070395ff000117ffff188080030395ff039680031ed1000119af00010293cf00011fff000119af000119af19b0030293cf00011fff02cd80070880c7000102ccff02cd80030880c70880c8030b8fb700010293cf00011fff00010dccaf00010293cf00011fff108080070880c700010880c70880c8030b8fb715c78c0904efff000395ff00010fa98100010296adb90001038ef0a5038ef0a6030296adb90296adba030fa98102a5d6bc050192eb9d01a294a005018e819f018e81a0031ed11e81d21124f3000102ccff02cd8003138fff0001138fff1390800304efff07f1c00102ccff000104e7912de4ff0104e79104e792031db2fd000125d79f0593c4d40103d9c6e703d9c6e8030280e1f70280e1f80325d79f02968dfb0301bb98cf01e0eff00504e79179c9860125d79f25d7a00301bfffe101bfffe2031db2fd24a9dc0502ccff24e79007138fff000125d79f00012df7000112b3ca8712b3ca88032df72df8030dd9f8ff0ddaa6f80525d79f25d7a00301f38fdf0298e7800504efff1acd800703d9c51bd9c60722b90001138fff1390800304efff000153d2f300016caced6cacee0353d2f353d2f4031ffffd73d2f20517ffff1880800303fbff08ec800564e300011383935b98aa011ffffd1ffffe031383931383940304fceb4ad0e00125d79f25d7a00301f7ffdf01f7ffe00304e0e31ce0e4076a9b22b094010fa715d9e013).1
set_option maxHeartbeats 0 in
theorem good85 : sharpCheck [([131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 37592 packed85 = true := by decide +kernel

def packed86 : SharpCert := (decodeCert 64 11744 0x160c7000115af00012e95000122b9000164e30001229b000147ff00010ad7000104cf00011ed11ed20324f3000124f324f40322b9000147ad47ae0364e3000101ac9101ac92036a9b00010296ad0296ae030fa702a5d60b23d7000103b4d103b4d20302a5d502a5d60323d723d80332b1000101c1cb01c1cc0301f385000101c1cb000101c1cb01c1cc0301f38503b4d20502a5d50498dc055689568a03039b00012e95000122b900016b9d000103abaf1fd5012e95000103d9c503d9c60322b9000103fbff03fc80036b9d04e79e096eb9000104e79d04e79e036eb96eba0328a70699f40104e79d04e79e030196e102d5d10335cd03889e0d4cb300015eef000101cae3000101caab0001038fef000102d2cf0001038fef05e2c0057bff00015eef000101cae3000101caab07fff00b0700014797000103f3ff0490e903070001479747a00501ee97000102b5b702b5b80360c700010395ff0396800315af000103abaf03abb0032e95000104efff04f08003479f0001479f47a0030392a503d9c60522b90001479f0001479f47a00303b4df03fc800564e3000104e0e304e0e403229b0198e601479f0001479f47a00304bbdf0583800547ff000110d59110d5920305caff05cb80030ad7000104efff04f0800305d5d705d5d80304cf0023d709bcb00104efff04f08003479f000117ffff18808003479f47a00305b6df05fe800532b1000117ffff1880800301c1cb000119c1cb19c1cc0304eee506b0b205039b00011fff2080030880c7000104eaeb0001428b00010ad2bf00010dccaf00010293cf00011fff00010dccaf00010293cf03abd7011fff108080070880c700011ffffd1ffffe030880c70880c80304eaeb00011ffffd1ffffe030cebb30cebb403428b00011ffffd1ffffe030dadbf0dadc0030ad2bf2880800f03abaf01a0a7f4011babaf1babb0032e95268be90101959f000101959f0195a00303e0bcc703e1d1e80540c0d540c0d60322b901fbf0b60102b7cd1eb3ce114cb30af4822710fd000104c48302e8c501038fdf0bfa9f01038fdf038fe00304efff000110809f000102ccff02cd800341000102ccff02cd80034142030fffdd1080a005038fdf000110809f00010ad4ff0ad580034100010ad4ff0ad580034142030fffdd1080a005038fdf1390800504efff1880800704c4830cc3e40701efc925bbb3017d7e0308bfbf48ffdc013ffdff3ffe80037d7e0308bfbf08bfc00317bfbf1fff800510809f000117bfbf000101a8d99f01a8d9a003028ca0a7000102c7a5d7000125e2bf000125e2bf25e2c00301a8d99f1cbcbee30125e2bf019a99d30101a8d99f01cebbe005028ca0a710d3d8920103dadc8703dadc880302c7a5d706a281e00901bdfdff0691c4800741000102c7a5d7000101a8d99f1092bd0101a8d99f01a8d9a003028ca0a70181a2bb0102c7a5d705fc9fa00701bdfec10491dc82050fffdd27bfe0070eb3ad1eb3ce055db10791800707ff000b9f04eee821).1
set_option maxHeartbeats 0 in
theorem good86 : sharpCheck [([13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],13184), ([37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],37592)] 64 [11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 11744 packed86 = true := by decide +kernel

def packed87 : SharpCert := (decodeCert 64 524288 0x162d8ff7794bc012281df2281e00362d8ff62d98003158cdf00012281df2281e00362d8ff02caf2e5012281df20cddcfa012df71dfdc0d3010dffd09f0dfffe98052281df03a4aa840362d8ff0184dae005158cdf77e5e0052698a102c0b3ac010198e19f0198e1a0032281df0397f98a010198e19f000102d1cbff00014affff00012df72df8034affff4b80800302d1cbff039ccc800509caa2ff000101f8f8bea112b6e7bada0101f8f8bea105fa8a94dd032fff0fa3a7d1b80101f8f8bea1000101c99fcef3ed01a9c7febfcc0153dff490b102c8dac29d8e052fff04b3d1b5e70502d08fdfff000128c0908fff28c09090800301aff0b29f000102a0ffc3c6bf02a0ffc3c6c00303efffbfe709e8f8c0aa0b2df701c8a8ffed0101f8f8bea10001218686bf851098f0edb601218686bf85218686bf860301f8f8bea122fefefda8052fff0001218686bf8508e684eb8101218686bf85218686bf860301f8f8bea10001029cffc3849f029cffc384a0032fff22feffada80707efffffff09e8f8eea2070ce6eeff2182f9b8050198e19f0db4d0a0072281df01bae3800562d8ff00011080abff00012fff30800305fffff08705fffff0880301dfffe3f701dfffe3f8031080abff1fdfc6b0030ce6eeff1ce79b8005029dbbff09b8cff703158cdf00014affff00011080abff1080ac80034affff4b8080030eceb7df0f99b7e0052698a101bfffe20908c0bd01ac9d83010198e19f019bc7c60104e3849f000102d1cbff000102d1cbff02d1cc800304e3849f07b4d0a00504e79edf00014affff00014affff4b80800307b4d09f00012df706e79aa7012df72df8034affff21e785012df70001048080c29f048080c2a00302a281c1df02ad8d98c30377e5dc9f01e482959e035698a1e701bd8bf2b4032df722cb9f034affff4badf80507b4d09f07fffe980704e79edf0ce6ef80070198e19f0ae384a0070184dadf00012281e3f72281e3f80301bdfdffff01bdfe8080031080abff1080ac8003039ccbff01ccf5d89db5010ac6afc3ff00010dbcba80b4df0dbcba80b4e00332ec8fffff01a6b4dbdc8205139cf7ff1fecafe0030be7deff15f8f2c00543e5bf02e1a1c00717bfbf01bdfe800b).1
set_option maxHeartbeats 0 in
theorem good87 : sharpCheck [] 64 [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed87 = true := by decide +kernel

def packed88 : SharpCert := (decodeCert 64 8192 0x147ff00010ad7000104cf000123d7000123d723d80332b100015689568a03039b000128a7000135cd5df6054cb3000150cf000164e30001229b000147ff00010ad7000104cf000164e300016a9b00010fa701dea80723d7000123d723d80332b1000102a5d502a5d6035689568a03039b000150cf00016b9d000101fc87000150cf000102ccd702ccd8036b9d03b7f6076eb900016eb96eba0328a7000103b7f5000103b7f503b7f6030196e104ced80535cd03889e0b4cb303d4d21510fd00012399239a0301ccaf01ccb0034cb3000104c48304c4840301efc9000104c483000116e99f00013ba5813ba582031ffffd48e0e7030196df088dd40105f1c48105f1c482031ffffd48de82030196df0196e00316e99f1880800504c4831bada405239900010196df00010196df0196e00316e99f0001158cdf158ce0032ed8df0001158cdf0001158cdf158ce0032ed8df43e5c00517bfbf000196df00012281df2281e00377e5df77e5e0032ed8df00010198e19f00012df70abc8e8c012df72df8030ce6eeff0ce79cf8050198e19f05889aa50301c8c09f02e1a1c00518d69f0182b1f70516e99f72ccfd0904e79d1ce79e0701ccaf06b3ce074cb302bbfe0510fd5db20507ff000150cf00010186ff000152d7000104cf000101dea701dea80323d7000102a5d502a5d60323d723d803018281000101f983000101f98301f9840307000101af9f000107000101af9f01afa80501fc87000150cf000102ccd702ccd8030186ff000101afa7000101afa701afa80303d3d70583800552d7000105d5d705d5d80304cf00010ba7e70ba7e80303b4d1000104d7cf00010ba7e700010dfdef00011fff0e9df0050196df00010196df0196e00306e9e7000106e9e706e9e80304d7cf00010bc1b70bc1b8030ba7e71880800903b4d113b48a0747ad69bb0103b4d1000117ffff0001039fa10001039fa1039fa20302cbad9f00010bb183dd29bf8dd8012df724a8e9f9010bb183dd0bb1b1d605039fa1000101ddbcccdf0001048080c29f0001088ffbffff088ffc808003048080c29f048080c2a00303b695f9bf07b696bbe00539e9c6a70297a69388052df7000101ddbcccdf000107b696bbdf07b696bbe00339e9f49f0297a6c180050bb4a2ff1cdff4990502cbad9f0dffd0a00701f7ffdf04c6cca20703b4d11bb4d20547ad03fc800501dea705daa80723d7000101afa7000101afa701afa80304aaff14cae6011ddaa71ddaa80323d705fe800701828108f9861510fd000104c483000106e1a706e1a80307ffdf07ffe00304c48304c4840302ccfb0791800507ff03edd0110b9f000ebf000102a5d502a5d60301a5d900010ee1870ee1880301afa7000101afa701afa80304aaff00010196df000116e99f000147e5d3000125d79f25d7a0030184dadf0184dae00313bfab000125d79f25d7a00301989a8b01989a8c0327e5d5000102c4a0ff02c4a1800325d79f000108aa90f108aa90f20302c4a0ff00010acad7ff00014affff00012df72df8034affff4b8080030acad7ff0b95d8800502c4a0ff0d8ef9800525d79f02e9f8a0050184dadf09f9d29a010b95d7ff0b95d8800303eed2ff03eed3800313bfab038ab3ed0102ebc78d000101dfffe3f701dfffe3f8031080abff1080ac800302ebc78d05efa6f3030caca39d0f97eaac0527e5d501e5d782091ffffd5ba580070196df32f3d70116e99f5fe5d40705daa71ddaa80701a5d907808207249d04de8d0107aaed000108d5b100010ad4ff0ad580034100010ad4ff00010ad4ff0ad58003410ad5c20507aaab00014136890141420307aaab07aaee0508d5b11080a00707ffdf00010ad4ff000127e5d527e5d6037d000127e5d500011898a900011898a91898aa0327e5d53ffe80057d27e6d40515a9ff00017d00013ffdff0bee8801018081e14095cf0102e9f89f0493e4f10105aade9700010189aad9a70189aad9a80308d59fff0dfffe9805018081e103e9fa82053ffdff01bfffe2057d3ffefe0515a9ff15aafe050ad4ff1ffffe0707aaed0cefa70101bfffe101bfffe2037d02c199b801018081e108b7e2dd01039687df039687e00303e9fa81058fa9a0033ffefd01c080e0051ffeff1ffffe0507aaed0ec3ea0308d5b10007ffdf22d5800907a49f1fa4a0090ebf01d8b80703e9000164e300016a9b000132ff000132b1000104eee504eee6033ce30012eb000171f7000171f70489d60304efff000106e9e700010a9dbf0cade10171f700010196df000106e9e700010a9dbf00011187a71187a80371f71390800904efff16e9a0090395ff000116e99f16e9a0030395ff0396800365ff000104efff02f2cb01138fff00011ffffd1ffffe03138fff1390800304efff1880800503fbff08ec800564e300011383931383940304fceb00010c8ccd0c8cce0313f3af13f3b0031383935881d90104fceb1880800504e0e309ddd0056a9b068fe1010196df0ddfdb010196df0196e0031cb49f1dcb800532ff00012ca98549a3bf0137959f3795a00329ea9f00010593f7f70593f7f80305daabdf000109e0afff09e0b0800307ffd09f019099ba0109e0afff2df0bef50107ffd09f11e080a00505daabdf0dd9fc80050285d3ff07dfffe0051dfdff7491a6070182810ce1fa1118fd000b9f0012a903baca1304cd0004e702bd801d).1
set_option maxHeartbeats 0 in
theorem good88 : sharpCheck [([8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8808), ([11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],11744), ([13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],13184), ([18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],18794), ([262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],262112), ([11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],11744), ([524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288)] 64 [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed88 = true := by decide +kernel

def packed89 : SharpCert := (decodeCert 64 368 0x15db1000107ff000107ff0880030b9f000104cf000123d7000132b10001039b000128a7000135cd5df6055db100015db15db20307ff000152d7000104cf000123d7000123d723d8030192ff54f40107ff0296800b0b9f01cec80f0ebf000101c9f701c9f8030ebf0ec00303e9000132b100013ce36f96052be900010281ff37da016f9502f196052be92bea030b9f00016a9b000132ff000132b100013ce3000143c5000122b9000164e300016a9b01aaad0132ff000105fdff05fe800332b1000101c1cb00010196c70196c80301c1cb01c1cc0304eee506b0b2053ce303d7960f2be9000103d9c5000122b91db6010281ff000105fdff05fe80036f950001019fcbfd000104d08bbf000107aa9d9f0bfaa8e0052eed9501ceb994052be90799800b0b9f02c3bc0d0ebf4d87013789000107a49f07a4a0030ebf45ca0503e949b40904cd000146e9000165b1000112bb000112bb12bc0301ac9b01bed8051dc900010180b1000105ece3000103d9b7000102ccff02cd8003138fff0001138fff1390800303d9b716e9b8050196c7000102ccff02cd8003138fff0001138fff1390800303d9b717f0980102ccff000104e6e1000104cdd704cdd80304e6e104e6e2031db2fd000104cdd7000101b6cba701b6cba80304cdd704cdd80304e6e1000101b6cba701b6cba80304cdd701b8c4ce0104e6e109b4ba051db2fd26e7b80702ccff24e6e007138fff000102cba3d700010198ad8f00010198ad8f0198ad900302cba3d703e3d0e80501b6cba70481ef800504cdd7000101bb98ff01bb99800337f6df3cc4b80503d9b719b6b8070196c71880800705ece30adce4070180b106ed96052be900010798ff079980031dc901c9e60704cd01ceb40904e70004b90001018af5018af6031ba900010186ff00017aff0001018af50001048bef000103f3ff07fff00507000107080303d9bd000103d9c503d9c60322b9000103fbff03fc80030186ff02d58a010582ff058380037aff31aa900105ffffff000148bf90d3cafb48bf90d3cafc037cb4eed8e4ed00017cb4eed8e4ed7cb4eed8e4ee033b88f7d3dcb101b7bde6acc1a00501dfffdf07dfffe00517ffff37acc20305fdff17b6d603018af50788f60d1ba903a8a00916f701a3b901019c91000117ffff00010ad4ff00014080b700014080b74080b80301bfffe10280809a0515aafd000102a6b89f02a6b8a00301d5aadf01d5aae0030ad4ff1ffffe0517ffff22d580050788f51f88f60532a101ceb40504e7000107000103fbf7000103fbff03fc80030186ff00010582ff058380037aff000106e1a706e1a803018ebf018ec00306f19f06f1a00305fdff05fe80030182810008f300378907c0800f04b93bc4090485000101bae501bae60311c911ca0365b1000101ddf901ddfa0376fb76fc030b9f000104c48904c48a0301ddf901ddfa0311c9000101888f0188900303df8d03df8e0301bae5000104c4891881cf011cc4891cc48a032393000117bedf00012698a101c3e7e20106f484ff06f48580032698a101b199b20308c19d048cffa80102e1a29f02e1a2a00317bedf4698a0071ce79d34a5fe0501bae506a2840711c901ccb00565b1000117ffff1880800301888f000117ffff00010ad4ff000133cfdd0001018cb083000102bfdfa1000114e5c70001568bb5000102bfdfa1000114e5c703aad0a00733cfdd000102d4c4e902d4c4ea0333cfdd01c2c2d603018cb0830494c4cc0915aafd000102d59fff02d5a0800305ffffff068080800301d5aadf01d5aae0030ad4ff01dfffe00917ffff22d5800501888f198890050690ef079980050b9f01829c071bdf0008bf0194f20907bf0004ff0004af35e30101c9f7000103968f000110d591000107aaed000110d5911880800503968f13eba20502c497000117ffff000105b4c69f05b4c6a00325d79f000109f98c8709f98c880308a5e0d703f2f18a0108a5e0d708a5e0d80305da9dbf0dfffe980501f7ffdf05b395bf0505daa71ddaa80501c9f707a4a00712a9000116e99f00013ba5813ba582031ffffd1ffffe030196df000125d49f25d4a00301bfffe101bfffe2031ffffd1ffffe030196df0196e00316e99f1880800503968f00010d8efbff0d8efc8003018b989f01cceffb031f96df73a5cd0176bb8f01da93f40504a0b91e9fea0722e501ff880706af00016887000104aaff000103b4d103b4d20302a5d502a5d60359a5000101afa7000101afa701afa80303b7f501ed9a01088fbf088fc00301afa700010ff0bf0ff0c003088fbf00011ffffd1ffffe030ff0bf00015688df5688e003088fbf1880800501afa709bee80503b7f504e79e0501ccaf06b3ce0765b1000137a0d1000137a0d137a0d203558fb1000121e5d5000137a0d1000137a0d103b1f5c003558fb101ae95da071ffffd01acb08207099ef700017eaea701c2da850306d1c705c781b60101e2f3e5000101958fa6dd01958fa6de034bd9a6df0485da8e950144e7b3dd0190c0dabe0504bebce10cd7b4d0050fa8bf1f99800746df0798c00b07b10015fd01c9c21f).1
set_option maxHeartbeats 0 in
theorem good89 : sharpCheck [([3181, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],3182), ([5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],5504), ([6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],6144), ([8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([15241, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],15242), ([16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],16382), ([8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192)] 64 [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 368 packed89 = true := by decide +kernel

def packed90 : SharpCert := (decodeCert 64 131072 0x116b3a516b3a6031fe0811fe082037d000116b3a5000116b3a516b3a6031fe081000116b3a54ff40109ead7000116b3a5209dfe051fe0813693a8057d3694a6071ffeff1ffffe0510809f000116b3a5000116b3a516b3a6033fdfff000114e1e7000110f2b7000114e1e725d4a0050189ecb900010189ecb90189ecba0316b3a51cfcd60110f2b752dfba0110f2b710f2b80314e1e700015386bf00015386bf5386c00305daabdf06adb2a00510f2b7000107f881e707f881e80307fffe9730f49aaf012da0b1ff2da0b2800307f881e70001048080c29f0001048080c29f048080c2a00303efffbfe707f08082880507fffe9714abc4b40505daabdf0ddaa9f80510f2b7038f94c90314e1e702e5ccbd050189ecb9000103ecb3eaa103ecb3eaa2030189ecb906ece7ec0316b3a501c5f480091fe081000102c2ddff000103a8f9df000103ead49f1e8ae80102c2ddff09d6ac800710f2b700015fdd80ff00011ac7c2a300015fdd80ff00012fff00012fff30800307a09fdbfb07a0a08bfc051ac7c2a37aa4c3a40542f2dddf01bd97a1840710f2b7028881b90314e1e700010aa29700010aa2970aa298030483fdf7000107f8828507f88286030483fdf70483fdf80303a8f9df00010483fdf70483fdf80303a8f9df03a8f9e00303ead49f00010b97cbf70b97cbf80302e8b29f0e8aa0b00b01bfffe104a8b282091ffffd01f4e1c80b41000114e1e7000114e1e714e1e8030189ecb937a7c30116b3a5000110f2b7000110f2b710f2b80314e1e7000106adb29f06adb2a00310f2b7000107f881e707f881e8030ddaa9f70ddaa9f80310f2b710f2b80314e1e725d4a0050189ecb9000103ecb3eaa103ecb3eaa2030189ecb901bf97f50316b3a501c5f480093fe0c101f4e28a090fffdd6693c609038fdf00011fe0ff000125d49f25d4a003018081e1018081e203209dfd000125d49f25d4a003018081e10c9c87a20125d49f0cd5c8f20107f881e7000119b0bbb5019ff1850119b0bbb519b0bbb60307f881e721a8bd9e050dfffe9715f8808005018081e101a5d68205209dfd01a09fe0051fe0ff3ffefe051ffeff000103fc809f03fc80a00305daabdf05daabe00325d49f000103fc809f00010aa29700010aa2970aa298030483fdf7038fb1d3010483fdf70483fdf80303fc809f088aa0b00705daabdf00015db8ecbf5db8ecc00325d49f0c99e2970701dfffdf0285d48005138fff52f0800704efff1885d807).1
set_option maxHeartbeats 0 in
theorem good90 : sharpCheck [] 64 [131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed90 = true := by decide +kernel

def packed91 : SharpCert := (decodeCert 64 9398 0x1019abf0001019abf019ac003038fdf0001019abf04ccb001019abf019ac003038fdf04aaa00504efff0001019abf00014100014142030ee59d00014100014142030ee59d0ee5e005019abf1080a007038fdf00010ee5df00010ee5df0ee5e003019abf00014100011fe0811fe082031ffffd1ffffe034142030ee59d19eaef0141000125d49f25d4a00301bfffe101bfffe2031ffffd22b6db034142030ee59d0ee5e005019abf1080a007038fdf1390800704efff099aa0070281ff00014100014142030fffdd1080a005038fdf000110809f00011ffffd1ffffe034100013bcd9100013bcd913bcd92031ffffd5bcd90054142030fffdd1080a005038fdf1390800504efff00013693a73693a8037d00013693a7000105b9e9000105b9e905b9ea033693a73bcd92057d3694a6051ffeff1ffffe0510809f00015693a5000114e1e7000114e1e714e1e8030184b2cf32c0b60105b9e900010184b2cf0184b2d00305b9e905b9ea033693a701f8b8f30110f2b702e09bc00110f2b710f2b80314e1e70296cae30110f2b701e1dc800110f2b710f2b80314e1e725d4a0050184b2cf02ffc9fd0125d49f00010dfffe970dfffe98030184b2cf01aa86f00505b9e9000103dfffc300010dfffe970dfffe98030189ecb904e9ebfe053693a701e5d4820b1ffffd01f4e1c80b4100010184b2cf01ecc20105b9e928e8b50105b9e905b9ea035693e701e080a2070fffdd6693c607038fdf00013bce8f2f85e40104b0ed000125d49f25d4a003018081e1018081e20304b0ed04b0ee033bce8f3ffefe051ffeff000125d49f000125d49f25d4a0030184b2cf000105daabdf05daabe00325d49f0792d2cd0105ffffff06808080030184b2cf01aa86f0055bcd8f0285d48007138fff6edd900704efff188080070281ff0a81e0071dff00014100014142030fffdd1080a005038fdf000110809f00011ffffd1ffffe034159abe6011fe0811fe082031ffffd3e8391034142030fffdd1080a005038fdf1390800504efff000281ff00013694a53694a6031ffeff00013693a70001019ecea100013693a701d4e1ca057d00010194e3c90194e3ca0309ead7000109ead709ead8033693a7000110f2b7000110f2b710f2b8030194e3c9000106adb29f000117baabff17baac800310f2b712a2f1dc010194e3c907d388a20709ead701c4f180013693a701e5d482097d68e78c071ffeff5693a60710809f000110f2b7000110f2b710f2b803019ecea101a2aac1016693c50295d4a0070a81df3a8180071dff0a9fe0090596c910d0ea0d).1
set_option maxHeartbeats 0 in
theorem good91 : sharpCheck [([131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 9398 packed91 = true := by decide +kernel

def packed92 : SharpCert := (decodeCert 64 4811582 0x106f5afdb000106f5afdb06f5afdc03048ea08f000178b09100010887fc810887fc820378b09178b092030b83cfeb0bfbfffe0503aeefff03f4dfb7014d909f000106c2e48f000106c2e48f06c2e490030980ac93000106c2e48f01d796a50106c2e48f06c2e490030980ac930fc390a40506f5afdb0695c594010980ac93000103b4d3868703b4d386880302cbad99ff02cbad9a800301b6ca90d701b6ca90d80329b5d39f29b5d3a0030980ac930cdf9dc80306f5afdb0ff5dbf005048ea08f000129b5d39f29b5d3a0030887fc81000129b5d39f000102dfdfffff02dfe0808003068080a087000116e9e09faf00011590dccfa348cee78aa60116eec3a8e342e98097b80701dfffe3f707e0808480050887fc8131bdcfa20578b091000129b5d39f01918bef9e0102dfdfffff02dfe080800307e08083ff07e0808480030980ac9332b5ffb4050b83cfeb1483fc800703aeefff000101dfffe3f701dfffe3f80317b2ebff389ae98e034d909f1ec2e0b00d02a080bb000116b8bfff1ca2acc401048ea08f32dbbf9e013db9cf9f3db9cfa003069c80db20e2e0ec070194d2a9000101e7f8c70001399d93f30001028dd3a0e7028dd3a0e80301e7f8c73b858cbc0504daebc7000103b4d386ff03b4d3878003029796f887029796f888033496a0ff000103b4d386ff03b4d3878003029796f887000102dfdfffff02dfe080800303b4d386ff058386d7d50102dfdfffff0999f8ac89d601239fbfd7ff2bb99386980302dfdfffff1be3c79ef50303b4d386ff0694b3878005029796f88705cbe9ff88053496a0ff0483f08bf70501d9bcffe702d6f3b6ed0501e7f8c700017babc3df000102e8aca287000102dfdfffff02dfe0808003029ca8ba9f0001029ca8ba9f029ca8baa0037babc3df01aceda5bd010397d3fdff0397d3fe800302e8aca287068080a0880701dba4f8af05befcde980704daebc70e84bca0050980ac9316e5d4fb0148e0a49748e0a4980306f5afdb000103b4d386ff000103bffec7ff03bffec8800303b4d386ff03b4d387800304bba2d8ef07eff5dff0050bbef3952898d5910b02a5d6bb14d9f9ae0f).1
set_option maxHeartbeats 0 in
theorem good92 : sharpCheck [] 64 [4811581, 2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 4811582 packed92 = true := by decide +kernel

def packed93 : SharpCert := (decodeCert 64 524288 0x10194d2a30194d2a40302cbad9f000103b4d2df00014d909f00014d909f4d90a00303b4d2df0481e3800502cbad9f06808080056d94bf00014d909f000103aeefff00014d909f03fc80a00502a080bb0381fba40102a080bb02a080bc0303baa8e50025d6dd000106f5afdb000106f5afdb06f5afdc030aa29700010fc390a30fc390a40306f5afdb000106f5afdb06f5afdc030aa29706ffd1f4050483fdf7000178b09178b0920306ffd1f312acb1a00178b0911195bfe40106ffd1f307f88286050483fdf70b83cfec0503aeefff0d8987f30107b2edf707b2edf8034d909f00010fc390a30be0889c010fc390a30fc390a40306f5afdb148c8790010aa297000103b4d383ff000103b4d383ff03b4d38480034badbe9f000103b4d383ff000103b4d383ff03b4d38480034badbe9f048080c2a00501cbe9bce7000102dfdfffff0001609ec1c3609ec1c40302dfdfffff02dfe080800303b4d383ff0001609ec1c30001609ec1c3609ec1c40302dfdfffff0001609ec1c30001609ec1c3609ec1c40302dfdfffff03bffec1c40503b4d383ff06f4d1c5c4074badbe9f0599cee3f70102dfdfffff02dfe080800303b4d383ff0001239fbfd7ff239fbfd8800302dfdfffff000125ff9fd7ff25ff9fd8800303b4d383ff06c1fce5f1054badbe9f048080c2a00501cbe9bce708abc9ff8809028dd3a0e707d9bd9ff00916c2e2971ae6faed030483fdf701b9d3d5a20103fc809f1ec2e0b00b05ffffff14ffd08c0d6d94bf07baa4e00b179e8f000103b4d2df000103fc809f00010887fc810887fc82030bfbfffd0bfbfffe0303fc809f09fff1870303b4d2df07b0d3800502cbad9f67acc70124c2e0af24c2e0b0030184b2cf0784b2d0071bed8f00010effd08b00010887fc9f0887fca00378aff300010887fc9f000101dfffe3f701dfffe3f8030887fc9f0887fca00378aff30980ac94050effd08b0ff880800502a080bb06caf9e401129880bb129880bc030194d2a30001068080a087000102dfdfffff00010e8ee388db000102dfdfffff10eec388dc05068080a08708dfe0a0880501dfffe3f707e0808480051bb4ceff1ef6d6cc0303ebccff169fefec093fdfff04abad800b).1
set_option maxHeartbeats 0 in
theorem good93 : sharpCheck [([4811581, 2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],4811582)] 64 [524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524288 packed93 = true := by decide +kernel

def packed94 : SharpCert := (decodeCert 64 75182 0x1019abf00014100014142030ee59d00014100014142030ee59d0ee5e005019abf1080a00707ffdf00017d00011fe08100011bed8f00011bed8f1bed90031fe0813bcd92057d1fe180051ffeff1ffffe050ee5df1ad4d6017d00016d94bf6d94c00312eda112eda2033ffdff48fcae0125d6dd000114dae9cf14dae9d0030bb4d0fd0bb4d0fe0302a5d6bb02e9ffd60325d6dd25d6de036d94bf0192eb9e0512eda1000102cbad9f02cbada0036d94bf03f9d29d0112eda1018081e2053ffdff71fdf7057d3ffefe051ffeff1ffffe050ee5df0ee5e003019abf00013fdfff00011bed8f00016d94bf6d94c003179e8f179e90031bed8f1bed90031fe08100016d94bf6d94c003179e8f7f83c20102a5d6bb02a5d6bc0325d6dd25d6de036d94bf6d94c003179e8f179e90031bed8f00016d94bf00010194d2a900010194d2a90194d2aa0302a5d6bb03baa8e60525d6dd000107f881e707f881e8030bb4d0fd0bb4d0fe0302a5d6bb02b187e20325d6dd25d6de036d94bf0192eb9e05179e8f000102cbad9f02cbada0036d94bf03e19aea01179e8f0184b2d0051bed8f01a09fe0071fe08152eba2071ffffd5bcd90074100011bed8f60e1bb01179e8f179e90031bed8f1bed90033fdfff00415bcdd2070ee59d1be9830125d6dd000114dae9cf14dae9d0030bb4d0fd0bb4d0fe0302a5d6bb02a5d6bc0325d6dd25d6de036d94bf0192eb9e050181d0ff018ad8b403019abf4fe0a00907ffdf188080070281ff00013bcd913bcd92037d00013bcd91000104b0ed06b893010192eb9d0192eb9e0312eda112eda20304b0ed04b0ee033bcd913ffe80057d3bce90051ffeff1ffffe0510809f00015bcd8f25fab4a00107dfffdf07dfffe00341000116dfd0ad16dfd0ae030fffdd6bcdb0070a81df1cc0ba051dff00011fe0811fe082037d0001209dfd209dfe031fe0815f9f80010192eb9d0192eb9e0312eda112eda203209dfd000102a5d6bb02a5d6bc030192eb9d0192eb9e0312eda1000116e594bf16e594c00312eda1018c8ed303209dfd338ba0051fe0813ffe80057d1fe180051ffeff1ffffe0510809f000102a5d6bb02a5d6bc030192eb9d0192eb9e03338b9f338ba0034fe09f4fe0a0030a9fdf1b95a5050194d10ccef20b).1
set_option maxHeartbeats 0 in
theorem good94 : sharpCheck [([524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],524288)] 64 [75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 75182 packed94 = true := by decide +kernel

def packed95 : SharpCert := (decodeCert 64 1048574 0x102ed90db000102c79ea300010483cfff0483d0800303aeefff000102ed90db000102c79ea308e39f800772fba305f9a5880107f8affd07f8affe030483cfff0483d0800302e4e99500010feef4af00010feef4af0feef4b0030dd1cead1dc0c2de0502aeddd100010dd1cead1bd68af6010dd1cead2cb2e8df0302aeddd11080ac80050483cfff00010887fc81328aa3a60125e5faa7000101bdf4e4bd01bdf4e4be0367f0f5df67f0f5e00325e5faa725e5faa80301dfffe3f70285e5dea0050887fc810887fc820305c9d2ab00012fff30800304f2a8ffff00012fff00012fff30800304f2a8ffff04f2a9b08005018dd6f08700010aaeadd0ff0aaeadd180032fff00010aaeadd0ff00011faba79ec1000101958cfecec50390efd582980101bdfe8da3d70e83fcf7f1ef0102dbf3d28cc50499f1dfb09e051faba79ec101b4b8a5ed88050aaeadd0ff29d9d4efc2052fff0aaeae81800504f2a8ffff01dc81e4b1bd01018dd6f087068080a0880701dfffe3f707dfffd480070dd1cead0dd1ceae0302aeddd1218ae099010483cfff1483fc800902e4e99512efcfe80704cbcbb308fb92d80502a5e5d902e3bbda0325e5fb000101eed49301eed494032df7000101eed49301eed494032df72df803039ccbff000101eed49301eed494032df7000101eed49301eed494032df72df803039ccbff039cf9f8056783ff000101eed493000101eed49301eed494032df7000101eed493000101eed49301eed494032df701ef828c05039ccbff000101eed493000101eed49301eed494032df7000101eed49300010689adf100010689adf10689adf20301eed49307f88286052df701ef828c05039ccbff058bce8c076783ff05f2d28c0903aeefff00012df72df803039ccbff039ccc80030495f3ff0495f4800305b4aeff00011e809ea300011e809ea31e809ea40301eed493000123b6c3a923b6c3aa031eddd7af000117cbd7ff00011eddd7af1eddd7b00317cbd7ff17cbd880031e809ea300012fff308003048080929f00012fff00012fff308003048080929f048080c2a00503ee90ebd307ee90fdf40501eed4935698a1e8092df7000135cbf6a3000107ee90fdf307ee90fdf40301eed49300012bfbc28c94f772eebb998e9c012bfbc28c94f72bfbc28c94f80318eda580828744e8e78c9780052df737baf8b0070483cfff00011eddd7af1eddd7b0033bbec8af3bbec8b00303aeefff000104f2a8ffff04f2a9808003038589bfff038589c0800305b4aeff2cd68fb00d72fba301caf1daf2012fff000129d9d4efc141bb97cce0032fff1bd08ac70307fdd9eaa307fdda9aa40525e5fb0dfffe980f01bfffe1088d90820b).1
set_option maxHeartbeats 0 in
theorem good95 : sharpCheck [] 64 [1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1048574 packed95 = true := by decide +kernel

def packed96 : SharpCert := (decodeCert 64 131072 0x117adbf000106b89f000115b4ef000115b4ef15b4f00306b89f1bed90051fe081000115b4ef000115b4ef15b4f00306b89f000115b4ef000115b4ef15b4f00306b89f1bed90051fe0813bcd920708d2bd000115b4ef000115b4ef15b4f0032698a1000115b4ef00010184b2cf0184b2d00315b4ef15b4f0032698a13bcd920508d2bd449fd00717adbf4698a0090792c900013fdfff000125e5fb000125e5fb25e5fc030199e7bf02cd93b4010199e7bf0199e7c00306b89f000102c79ea302c79ea40372fba30cc58d0125e5fb000104e79edf04e79ee00372fba300012df7000102aeafd902aeafda032df72df80306e8b99506e8e78e050197978900012df72df80306e8b995000102aeafd9000105c9d28d05c9d28e0302aeafd902aeafda032df7000105c9d28d05c9d28e0302aeafd96ee7d30105c9d28d0ff8f7900102aeafd907f881e8052df702aeddd20506e8b995099796e8070197978907ffd0a00503b4b4a904cbcbb40502a5e5d905a8d6920325e5fb0198e1a0050199e7bf000101ef828b000101ef828b01ef828c0307ffd09f00010689add300010689add30689add40301ef828b03e4d6de010887fc9f0887fca0030689add308f38792010887fc9f0887fca0030689add30689add40301ef828b07f8afe00507ffd09f0ff880800702a080bb000107f8afdf07f8afe00307ffd09f7f9bd3db0102f5ded09f02f5ded0a0030ff7ffff0ff880800302a080bb0a9fd0dc0504f9e7831188b9ec0906b89f02b98180091fe081001ffffd0285e5dc0b0792c946f2ca0507d395000146989f000101f99695000101f9969501f996960304e79edf00010686ba890686ba8a0301f9969500010686ba890af383cefc0102dfdfffff02dfe0808003068080a08708b6b7d197030199e7c09706d2f7bc98034698a3df01c0d68bc0031080abff1498bfaf030686ba8915daa9d50301f9969507ffd0a00504e79edf06e0b4f6050198e19f00010dc583a700010dc583a70dc583a8032df700010dc583a733a8aca0012df70dc5b1a005039ccbff00010383b584ff00010383b584ff0383b58580037ccbbd9f000102dfdfffff02dfe08080030383b584ff000102dfdfffff02dfe08080030383b584ff0383b58580037ccbbd9f048080c2a00503efffbfe707f0808288072df70001019fe49fb5019fe49fb6030383b584ff00010383b584ff0383b585800304eccbaaff07f080b08005039ccbff05879a870502e9ee890dc7eaf20101f9969532b9bd900105ffffff1bc581c00d01dfffdf09d995f6090ee5df54fe8005099a9f2fadc009).1
set_option maxHeartbeats 0 in
theorem good96 : sharpCheck [([1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1048574)] 64 [131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed96 = true := by decide +kernel

def packed97 : SharpCert := (decodeCert 64 52322 0x10792c900010792c90792ca0307d39500010792c900010792c90792ca0307d3950ee5e005099a9f000281ff000115b4ef15b4f00346989f000101aa98cb0001228ab50001228ab5228ab603029d93ef02bf9ea60515b4ef000102bf9ea5000104c594a9059dd4dc010cc4e4c90cc4e4ca0302bf9ea50784b2d00515b4ef02d4d396052698a10001039894c903ade4df01228ab502fdfcb501039894c9000108c2cdbf000108c2cdbf08c2cdc0035698cfdf5edb9da0050cc4e4c90cc4e4ca03228ab507968add0572fba3388e89de0102a5e5d904f7e9d90301e5e5dd06938082091ffffd0285e5dc090792c9000101bfcdbb000101ef828b01ef828c030f99b7df0f99b7e0034daae9028cf8a60512efb572fbb5071dff000106b89f06b8a00328b2bf00012eeadf2eeae00317adbf000110deb5000110deb510deb60302b2c8df000103fc809f03fc80a00304d6c0a900010ad08f00010ad08f0ad090030483cfff06d4e0ae010483cfff0483d0800303fc809f00010ad08f19c18bc4010ad08f0ad090030483cfff188cf2b70107f8affd000102dfdfffff000102c69dd3ff0bcfedecc70102c69dd3ff02c69dd4800302dfdfffff05a5fdd4800507f080afff0acfe0b080050483cfff0bfbfffe0503fc809f088aa0b00704d6c0a90ce0e0da0902c3a7950799e7c00506b89f000104e3849f0001039ccbff000104e3849f07ffd0a00504d6c0a90782dade01039ccbff000107f8afdf000107e888809f07e88880a00307f8afdf07f8afe003039ccbff0b94fbe00504e3849f19c78cda0107f8afdf000102c69dd3ff00010ca08aabff0ca08aac800302c69dd3ff02c69dd4800302dfdfffff429e8c94f4010ca08aabff12afcbcdb30302c69dd3ff37c8c98aed0102dfdfffff0dd0af95d20507f080afff0d95fe84800707ffd09f0ff880800504d6c0a90cd690ca0710deb5000107f8afdf07f8afe00307ffd09f000102828be0cb00010491cc95fd00010491cc95fd0491cc95fe0302828be0cb0693d7f6ca0501868fe9d5000137c0b58edf000153d8d79eff53d8d79f800311d9b0a09f4999e5af80054ea09fff03d6bbeaa2070ff7ffff26d8d3c20304e79edf0ce6ef800502b980ff0c83a480093fdfff0389bfb6090792c908dde4ff0102fff3c902fff3ca03138db55a80800902c79d1ce79e0d).1
set_option maxHeartbeats 0 in
theorem good97 : sharpCheck [([131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 52322 packed97 = true := by decide +kernel

def packed98 : SharpCert := (decodeCert 64 98048 0x1138fff00011ffffd1ffffe03138fff1390800304efff00016d94bf6d94c00372eb9f00015386bf5386c00303b4d2df03c2b0f40302b6cbb7000103b4d2df0984b2ca0107ffd09f07ffd0a00303b4d2df03f9fe9f0302b6cbb705eb9e980514e1e700015386bf000107acc9df000107acc9df07acc9e0035386bf07ffd0a00503b4d2df00012df7000109e0828709e08288032df72df80307acc9df00012df70ed9a497012df72df80307acc9df07acf7d8055386bf000109e0828709e08288032df7000109e082870001018487e8a7018487e8a8032df709e0b0800507acc9df16858bb6015386bf09a1b0fe0703b4d2df0bb4d0f80902b6cbb700014383d0974383d0980314e1e706d386c0096d94bf000113c082b113c082b203069ffbff0001069ffbff069ffc800309e0afff000113c082b1000160c7e7ed000101eeb48a8900015cf991fd5cf991fe0301eeb48a8901eeb48a8a0301ccbfe1c503baf3ebd00513c082b17487eaa005069ffbff2bc1fad60109e0afff23c0aeb20707acc9df01dfe7dfb0015386bf000101a6bebff9000101a6bebff901a6bebffa03059fee80850001059fee8085059fee80860302dfdfffff03affbda0101a6bebff9000133c2dc848133c2dc84820301a6bebff901d8d5f2a903059fee8085000134e99ac3fb000104cce6fbfd04cce6fbfe0334e99ac3fb34e99ac3fc03059fee80853a8988c4820502dfdfffff09a68cc0800703b4d383ff000133c2dc8481000133c2dc848133c2dc84820301a6bebff9000134e99ac3fb34e99ac3fc03059fee808509d58b8f8b010ebff4bf9f2addd29fc40158bbaeb0df01e5e8faa6d80158bbaeb0df58bbaeb0e00322978acbfd21b69be4a3d90101bb96f7bbfd02f0c9bca2c4033a8988c48101c39bb68080090694b383ff409dbbc882095cf991fd00011dcaa3cfff1dcaa3d0800339b681bff901d2dbeaf5bd010c919a968345c79bd5fe0503e6b3eaa1119e8cc0a00d06ed94bf1eed90e00b72eb9f07a7868a0917ffff018aeba0050281ff1a828007).1
set_option maxHeartbeats 0 in
theorem good98 : sharpCheck [] 64 [98047, 94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 98048 packed98 = true := by decide +kernel

def packed99 : SharpCert := (decodeCert 64 8192 0x10194d10194d20302a5d502a5d60359a500011dff00011dff1e800302c79d02e59e0501ccaf02a1f6034cb3000101badf000101badf01bae0031dff000101badf0001479f000101badf028280051dff01d8e00503baa700010281ff00010281ff028280031dff00010281ff0682e30104efff04f080030281ff028280031dff02a080050194d1000104efff000104aa9f000104aa9f04aaa00304efff099aa0050281ff000104efff07bb8a01138fff1390800304efff06f1a7030281ff06f280051dff000104efff04fc8001138fff1390800304efff088be9030281ff001dff079080070194d108a4d20902a5d505daa80959a50001099a9f0001099a9f099aa0030281ff000110edb510edb6030281ff028280031dff000110edb510edb6030281ff03d0e60110edb5000101a9bfd501a9bfd60301bfffe10290a09d031ffffd2487d4030792c91dcc9a0110edb5188080050281ff12efb6051dff07f4d10502c79d0001ccaf0fcdee0b4cb306b8e20b18fd00010281ff00010281ff028280031dff00010281ff000108edd508edd60307ffdf07ffe0030281ff028280031dff02a0800503baa70001019abf019ac00307ffdf0001019abf0001019abf019ac00307ffdf099aa0050281ff17830107ffdf000110809f0e84d2014100013bcd913bcd92031ffffd1ffffe034142030fffdd1080a00507ffdf188080050281ff0a81e0051dff01c9b30107ffdf000110809f09e0fc014100011fe0811fe082031ffffd1ffffe034142030fffdd1080a00507ffdf188080050281ff000110809f00011ffffd1ffffe03410192dbf8014142030fffdd1080a00507ffdf000125d79f25d7a00301f7ffdf01f7ffe0030281ff1a8280071dff0a9fe0070194d10002a5d50dda880b01bed7079980091dc90009b501e5d80b).1
set_option maxHeartbeats 0 in
theorem good99 : sharpCheck [([9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],9398), ([75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],75182), ([52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],52322), ([98047, 94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],98048)] 64 [8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed99 = true := by decide +kernel

def packed100 : SharpCert := (decodeCert 64 13184 0x104cd9500010883d700010ee5df00010ee5df0ee5e0030883d716e9b8050196c700010ee5df00010ee5df0ee5e0030883d7000116abc700011bed8f1bed900316abc716abc80329b4b700011bed8f00011bed8f1bed900316abc700010184b2cf0184b2d0031bed8f000102cba3d7000102cba3d702cba3d8030184b2cf000103b4dca700010887fc9f0887fca0030ff7ffff0ff880800303b4dca703b4dca80303cfd6a70784b2d0051bed8f03ebc3b80716abc741e1c60509b4b900010184b2cf0184b2d0031bed8f00010184b2cf0accc2f6011bed8f01a09fe00516abc700010194dbeb000102ed90db61a6bc010194dbeb0481ecc80502cba3d700010aa29700010aa2970aa298030483fdf700010483fdf70483fdf80303aeefff46e4a2010481ecc700010aa297000116b8bfff00012fff308003048080929f0001048080929f04808092a00303eff59dcf07eff5aff0050aa29716c2e298050483fdf700012fff00012fff30800307e887d08107e8888082050bfbfffd0dc7e0ee0303aeefff3fb8dfae010481ecc71ea4b0e90902cba3d70e8aa0b00b01b6cba70596caec0709b4b93bcd92071ffffd5bcd90090ee5df000101eee5bf01eee5c0030883d756c9b8090196c7188080070281ff000116e9b700013298d7000103cfd6a703cfd6a8033298d73298d803409def72b6c8050196c7000101a68e8f49f2d90101a68e8f01a68e90030184b2cf0ed5b8b10173cd8f039e8df0070281ff1a8280071dff000116e9b720dbc30116abc7000107b0dcc707b0dcc8030481eeff0481ef8003409def56c9b8050196c70001048ea08f04d599aa010bf3ffff1082a09005029fff1aa0800704cd951087b60b2be904f98005).1
set_option maxHeartbeats 0 in
theorem good100 : sharpCheck [] 64 [13183, 9397, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 13184 packed100 = true := by decide +kernel

def packed101 : SharpCert := (decodeCert 64 18794 0x1018fcf000106f48700010ee5df00011ffffd1ffffe030ee5df0ee5e003018fcf13cbe6010ff5af0ff5b00306f48716e9b8070196c700010ee5df00011ffffd1ffffe030ee5df0ee5e003018fcf00011ffffd1ffffe030ff5af0ff5b00306f487000116abc7000101aa9f000101aa9f01aaa00301a09fdf000114e5c7000114e5c714e5c80301a09fdf01b585a80516abc701b7f5c80729b4b7000103cb99fb03cb99fc0313bba7000103ded5a303ded5a40301aa9f000105eb9ab700014d909f00014d909f4d90a00305eb9ab706b8aad80513bba7000105fed5df05fed5e00301aa9f068080800701a09fdf000106fc809f06fc80a00307f8afdf000106fc809f000106fc809f06fc80a00307f8afdf0ef4b0800507ffd09f000106fc809f17cc828901018bfbff0001018bfbff018bfc800306fc809f0887fca00507f8afdf000142d2bf9f42d2bfa003018bfbff15adadde01018bfbff018bfc800306fc809f000142d2bf9f0001018df1f1c70001189bf0bf0001018df1f1c701a68de2880575cd8bf7000101a68de28754ffa8820101a68de28701a68de2880375cd8bf7029bdaee800527e098df05d1d8b0f801019dada4d7019dada4d80342d2bf9f02edf1d5c009018bfbff269bfbe00106fc809f4adabbc00707f8afdf1080ac800707ffd09f16f480a00702a080bb00014adabbbf4adabbc00307f8afdf00014adabbbf000122fefefda722fefefda80307e888809f07e88880a00307f8afdf52d2eba0050a9fd0db129880bc0505809fa317989fe0093fdfff02a4e9c00916e9b756c9b8070196c7188080090281ff000116e9b700010ef4afff0ef4b080030ff6b9b70ff6b9b8030398c71a8280051dff00011ffffd1ffffe030ff5af54e1c3010ff5af0ff5b0030aaacf1aa0800504cd951087b60d).1
set_option maxHeartbeats 0 in
theorem good101 : sharpCheck [] 64 [18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 18794 packed101 = true := by decide +kernel

def packed102 : SharpCert := (decodeCert 64 15824 0x104eb9504eb960312eb00010196c70001138fff1390800303d9b703d9b8030196c702ccc6032387000103d9b70001138fff1390800303d9b703d9b8030196c70001138fff1390800303d9b700010298c503b1e10109b4b909b4ba030298c50298c6031de7b71ffffe05138fff039fec0116abc716abc8030bccff07bdb70116abc7000101a09fdf0484a798010bb4acc70bb4acc80303ebc3b703ebc3b80316abc701b6cba8050bccff21f8c8051de7b7000101a09fdf000107ffd09f000107f8afdf00010887fc9f0887fca00307f8afdf07f8afe00307ffd09f0ff880800507a09fdf0f9ff080053fdfff01dfffe005138fff3cc4b80703d9b716e9b8050196c704f0800523870593880701def7000103d9b70001138fff1390800303d9b703d9b8030196c70001138fff1390800303d9b70798a40109b4b909b4ba031ffffd1ffffe03138fff09c498b20101f38fdf01f38fe00303d9b716e9b8050196c704f080052387169bd001138fff1390800303d9b7000109b4b909b4ba030298c5000109b4b903c3d4ef0109e0afff09e0b080030bb4acc70bb4acc8030481eeff04b3ace40309b4b909b4ba030298c50bcd80051de7b71ffffe05138fff06b9bcca0103d9b71c94b8050196c73da4ba010298c5000125d583c100011de7baff43bcbec205069ffbff00011de7baff00012fff00012fff30800305fffff087068080a0880501dfffe3f702bbadd3c303069ffbff2487b7800509e0afff00012fff308003079cc395bd079cc395be0353bceac102efe3d18c030fbfd08127d9af9c070298c561b4c0031de7b71ffffe0517ffff1d9ed90323870c9ea00701def706f2800904eb950883de0912eb02ba8f0304ad179a05).1
set_option maxHeartbeats 0 in
theorem good102 : sharpCheck [] 64 [15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 15824 packed102 = true := by decide +kernel

def packed103 : SharpCert := (decodeCert 64 8192 0x14cb34cb40304ad00014cb3000159a500014cb301a5da0504ad50e20514cf000101a5d901a5da0304ad000101a5d9000102a5d502a5d60301a5d901a5da0304ad01aa880514cf18fe051dc9000112eb00011dff1e800304cd9504cd960312eb12ec0304ad0014cf00011dff00010281ff54f5011dff02a0800504cd9504eb960512eb00011dff00011dff1e800304cd950012eb04fe820704ad000101def701def80304eb9500014142030fffdd0fffde0306e997000109b4b909b4ba037d7e031ffeff1fff800310809f000116abc716abc80309b4b9000116abc734f782a30116abc74afdd30309b4b91fe082051ffffd29b4b80541000116abc716abc80329b4b70183e4f7014129b4fa050fffdd10d3900506e99716e9b8050196c711a8f5017d7e031ffeff1fff800310809f000101a09fdf01a09fe0031fe081029ed2d70101bfffe101bfffe2031ffffd3fe080054153dfdc013fe0c13fe0c2030fffdd1195da0506e99773cfe60101f6e99701f6e998030196c718808007238700017d7e030297c700017d179c97011fe0811fe082037d3d84030297c70298c6051de7b71fff800510809f02cea8011de7b72f86f9011fe08102e88681010298c5000103fc809f03fc80a00307c298a707c298a8031de7b73fe08007410ffae90121f8c703b591d8011de7f93fe0c2050fffdd2de7d80706e99702a798fe0101b9cf18a3880701def700017d59c6b7013ffdff3ffe80037d0fab8c031ffeff1ffffe0510809f3d868f010a81df1a82800504eb950eecf60b12eb00011f80811f80820304ad0582b00714cf2bea071dc949b40909b53ffe09).1
set_option maxHeartbeats 0 in
theorem good103 : sharpCheck [([18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],18794), ([15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],15824)] 64 [8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed103 = true := by decide +kernel

def packed104 : SharpCert := (decodeCert 64 384 0x114cf000114cf14d0031dc9000114cf000114cf14d0031dc9329a0509b50004b9000104c5000104c504c6033789000104ad000101def70001238723880301def701def80304fe8106dcfa0504ad04ae0304c500010281ff00011dff00010281ff00010281ff028280031dff02a0800504e0810780820704ad000101def70001238723880301def701def8030582af06e1a80504c508f40537893ffe0704b9408a0710c5000165b1000101bed701bed8031dc9000104cd9504cd96032be9001dc949b40509b50004b900011dff00010281ff028280031dff1e800304e8f50586f60537890001018ab887000102b48db7000104aaeec7000102b48db706defc800537cbff000109fdf7f709fdf7f8033afaef2d9eaaa7010bfbfffd0bfbfffe030b80b2ef0b80b2f0037b8d8f05ac99c00b04b93bc40510c501a1b20b129100011dff1e800302c79d02c79e0301ccaf01ccb00305c9000102d2b100011dff00010281ff028280031dff1e800302d2b102f0b20501c19b00010281ff00010281ff028280031dff00010281ff00010281ff028280031dff02a0800502c79d0001099a9f099aa0030281ff0bd0b60117ffff188080030281ff028280031dff1fc0ee011ffffd1ffffe0317ffff188080030281ff01c4d4ac012698a12698a2031ffffd3bdcb8031a81ff1a8280031dff02a0800502c79d06b3a2070b930001099a9f099aa0030281ff000117ffff188080030281ff028280031dff00011ffffd1ffffe0317ffff188080030281ff01c19fbe0102cdcd8102cdcd82031ffffd1ffffe031a81ff1a8280031dff02a0800502c79d00011fe081000106b89f000106b89f17e2df031fe0812698a2051ffffd3fe080050ee5df000154fdff54fe80030e81bd1ce79e050b9307899b0901c19b06b3ce0b05c9049998075fe700010281ff00010281ff028280031dff00010281ff5fb6010281ff028280031dff02a080050499970eb1ec011fe0811fe082031ffffd1ffffe030ee5df000101be90af0394f0d10101acb08103c7b3d9050ee5df0ee5e0030fd3b71eb998055fe7079980094e9101b3c40715ed78d00f).1
set_option maxHeartbeats 0 in
theorem good104 : sharpCheck [([8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([13183, 9397, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],13184), ([8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192)] 64 [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 384 packed104 = true := by decide +kernel

def packed105 : SharpCert := (decodeCert 64 4194272 0x1019fed95019fed960302a0bfdf0001019fed95000101ba978101ba978203029f9387000101ba978101ba978203029f9387029f938803019fed9503bf809e0502a0bfdf03c0acf60534efff0001019fed950001019fed95019fed960302a0bfdf000101b5b38701b5b38803019fed95000101b5b387000169dfff69e0800301b5b38701b5b38803019fed9502d5a09e0502a0bfdf03c0acf60534efff03f59cf60741ffff0001019fed95019fed960302a0bfdf0001019fed950001029f93870001029f9387029f938803019fed9503bf809e0502a0bfdf03c0acf60534efff0001019fed95000101b5b38701b5b38803019fed95019fed960302a0bfdf000169dfff000104c0fdf904c0fdfa0369dfff69e0800301b5b387000104c0fdf904c0fdfa0369dfff000104c0fdf9000116c581ff16c582800304c0fdf904c0fdfa0369dfff05aaddfa0501b5b387029f938805019fed95000104c0fdf904c0fdfa0369dfff000104c0fdf900016db8cee76db8cee80316c581ff16c582800304c0fdf90ad4aa8c0369dfff05aaddfa0501b5b387000104c0fdf90001028de2ffbf028de2ffc00316c581ff16c582800304c0fdf907d6da8f0369dfff000101cbd7bea70001048080c29f048080c2a00301cbd7bea701cbd7bea803028de2ffbf03d9babde80516c581ff16c582800304c0fdf97d9ebee20169dfff0bacc2fa0501b5b38706e0918207019fed9503bf809e0702a0bfdf05dfbffe0934efff03f59cf60741ffff0397afe0077abaff0001019fed95019fed96030397afdf0001019fed950001019fed95019fed96030397afdf04b79cf6057abaff0491eae0050181a4df0001019fed95000103d9aa89000103d9aa8903d9aa8a03019fed9504f997a0050397afdf0001019fed95000106e09181000106e0918106e0918203019fed9507fffe98050397afdf04b79cf60501fbdfdf06b2fcd60708b1ff000104c0fdf904c0fdfa0303bf809d03bf809e0302a0bfdf05a0ed8a0334efff000102d5a09d02d5a09e0302a0bfdf000104c0fdf904c0fdfa0369dfff000104c0fdf91793a4f80104c0fdf904c0fdfa0369dfff05aaddfa0502d5a09d000104c0fdf9078591f90169dfff0a9795a90102d5a09d07fffe980702a0bfdf05dfbffe0734efff02d5afe00501bcbaff00010491eadf0491eae0030181a4df00011affa9af1affa9b00307fffe9707fffe980305938fbf08cebcb20308b1ff02fb81e00932cac70001019fed950001019fed95019fed960302a0bfdf0001029f938772d9b801029f9387029f938803019fed95000104c0fdf900011affa9af1affa9b00304c0fdf904c0fdfa03029f9387000104c0fdf93886cbc80104c0fdf904c0fdfa03029f938706e0918205019fed9507fffe980702a0bfdf05dfbffe0701f1aaff01a9d9fc01019fed95000106e0918125c6ddfe0106e0918106e0918203019fed9507fffe98050491eadf05b1d7f60501bca1a706edf99e0931f3f70680808011).1
set_option maxHeartbeats 0 in
theorem good105 : sharpCheck [] 64 [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 4194272 packed105 = true := by decide +kernel

def packed106 : SharpCert := (decodeCert 64 262112 0x10eb9ef00012ebac7000164bebf64bec00301a6f097000169e09d69e09e0304f5dfdf04f5dfe00303dfc09f03dfc0a00301a6f09701a6f098032ebac701d5aae0050ad4ff0001019fed95019fed960302a0bfdf02a0bfe00334efff000102a0bfdf02a0bfe00334efff34f0800341ffff0001019fed95019fed960302a0bfdf02a0bfe00334efff0001019fed950001019fed95019fed960302a0bfdf03c0acf60534efff34f0800341ffff76f080057abaff00010397afdf0397afe0037abaff7abb80030181a4df52c1a60101fbdfdf02e5d3de0308b1ff4b99830134efff34f0800301bcbaff00010181a4df000108b1ff02c691e00732cac70001019fed95019fed960302a0bfdf02a0bfe00301f1aaff00010491eadf0491eae00301bca1a703adcca80531f3f7000198b6a7000106d0918b0001068dce9f068dcea0030a82afdd000119f2addd19f2adde030a82afdd0a82afde0306d0918b10d2c0ea05019fed9506ffc3b301068dce9f000115d1a4c115d1a4c20313e4dfbd000115d1a4c100014ac7cedf000115d1a4c16098f3a20513e4dfbd29b6848005068dce9f19f2adde050a82afdd00016098f3a1000106abb2bfff018ff6e8ea0140cff19f000106ec82b19f06ec82b1a0036098f3a107cc9ba4c20719f2addd7a8ba180050a82afdd0a82afde0306d0918b24fc8f9d01019fed9517fffca00902a0bfdf000129b683ff29b6848003068dce9f000115d1a4c100014ac7cedf24f3b4850115d1a4c16098f3a20513e4dfbd5fef95016c8291970001068080a087000103b3c0fe81000104bcbf81fd33aea6c60103b3c0fe8107f080808005068080a08709b3c19e8a056c82919706ec82b1a00573fdd2df01dfffe3f805068dce9f2fc3d2a0070a82afdd000101848dd0dd01848dd0de030a90be8132ea91ad0704f7f6c70f88b4ca090eb9ef00014fcab3b700010affaba7000174f88c8700014fcab3b7000107efffffff07f08080800307d580d8d707d580d8d8030affaba701cfc1eae8071fa6ecb779f0cb9807398fc705bfc0801541000141ffff000141ffff428080037abaff00010181a4df000108b1ff000101bcbaff00010181a4df000108b1ff02c691e00732cac7000101bca1a701bca1a80331f3f7000141ffff01e1a18d0169dfff69e0800304f5dffd04f5dffe0334efff34f0800341ffff428080037abaff54a0a1010181a4df000101fbdfdf01fbdfe00308b1ff0385baa00169dfff000104c0fdf912f9899d0104c0fdf904c0fdfa0369dfff05aaddfa0504f5dffd05dfbffe0534efff34f0800301bcbaff00010181a4df02d897c00108b1ff02d4bdce0732cac702f1eede0101f1aaff5e97d40101bca1a703adcca80531f3f703aad0a00d0198b6a700010a90be81000129b683ff29b6848003068dce9f000115d1a4c11ac7c2870115d1a4c124f48a960313e4dfbd000127fbb4a7000105cff49cbf000105d884ebdf05d884ebe00327fbb4a705f7efd0e80501dfffe3f70287fb98a005068dce9f2fc3d2a0070a82afdd000102988b969d02988b969e030a90be811ce4af810704f7f6c70f88b4ca050eb9ef00015ac9dedf000174f88c8700015ac9dedf01cfc1eae8051fa6ecb779f0cb9805399089058ad0c21307aaab37c380930101dfffe3f701dfffe3f80314c0fc8114c0fc820305dfbffd07a181d00376efff000106c583f706c583f8031b97abff1b97ac800304cffaed05c6eaee0508d5b157c9d80d).1
set_option maxHeartbeats 0 in
theorem good106 : sharpCheck [([4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],4194272)] 64 [262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 262112 packed106 = true := by decide +kernel

def packed107 : SharpCert := (decodeCert 64 8192 0x10ad4ff0ad5800307aaed000108d5b100010ad4ff0ad580034100010ad4ff000115aafd000115aafd15aafe030ad4ff1ffffe05410ad5c20507aaab000141000141420307aaab07aaee0508d5b11080a00707ffdf00011990c71990c80315a9ff00011990c71990c80315a9ff15aa80030ad4ff0001198fc900010eb9ef0001198fc927c9ba057d00010eb9ef0001198fc9000131f3f731f3f803018081e1018081e20318b4c50383b60118b4c518b4c6030eb9ef0001018081e1018081e20326eeb526eeb603198fc93ffe80077d27cab80715a9ff0001198fc90001198fc9198fca037d6bae860126eeb50001018081e1018081e20326eeb526eeb603198fc9000164bebf64bec003018081e1000164bebf000104f5dfdf04f5dfe00376efff76f08003028491df000169e09d69e09e0304f5dfdf04f5dfe00302fb81df02fb81e00364bebf02e8d0a005018081e101e4c0a20526eeb501adbeda0169e09d69e09e0304f5dfdf04f5dfe00303dfc09f03dfc0a003018081e11696fc9b011efffe811efffe820326eeb501a6f09805198fc901bfffe2077d3ffefe0715a9ff2ebac8070ad4ff398fc80907aaed0199d6e1017d0001018081e1000102a0bfdf02a0bfe00376efff000104c0fdf904c0fdfa0303bf809d03bf809e0302a0bfdf04d7e6a50376efff76f0800302e8d09f03dfc0a005018081e101dde6c6033ffdff000105fffff08705fffff0880301dfffe3f701dfffe3f80314c0fc8114c0fc820305dfbffd08fa93f70376efff000106c583f706c583f8031b97abff1b97ac800304a8d081059fc082057d01c080e0071ffeff1ffffe0507aaed07aaee0308d5b10007ffdf37ff800b07bfff1fc08009).1
set_option maxHeartbeats 0 in
theorem good107 : sharpCheck [([262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],262112)] 64 [8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed107 = true := by decide +kernel

def packed108 : SharpCert := (decodeCert 64 3182 0x6db0132ed32ee030d8f0d90030ea5000116a116a2030d8f00011ccb00010d8ff90001029fe0a7029fe0a8030d8ff90d8ffa031ffffd2d8ff80516adff16ae800301d1ff00016cf0bf6cf0c00301bfffe1000102d2838f00010196eaef000101f6d1fd000103e8edff05dfbffe0576bfff00010a90be81000104b0fe83000104b0fe8304b0fe840305dfbffd0a90be820576bfff0b86fe820501fc8fdf00010b96cfff0b96d0800301fc8fdf01fc8fe0036cf0bf000101eca2a504d1b2eb0101eca2a501eca2a6032df7000101eca2a5000101eca2a501eca2a6032df701ecd09e0506b7a1ff000101eca2a507da88f50101eca2a501eca2a6032df707db8eed0101eca2a514d4fd9c012df701ecd09e0506b7a1ff08a3f29e0702d2838f00010fdfa2e700010fdfa2e70fdfa2e8032df701888bb59b012df72df8030989a58f18e8f5f0070196eaef00010fdfa2e74ecaafab010fdfa2e70fdfa2e8032df70ad2a8d70104c0d0812ca2a7d10101f6d1fd00012fff30800307f6b7a1ff07f6b7a2800303e8edff19ffe0e00b76bfff00010df380c100010188b3dfc10188b3dfc20301eca2a5000102e5dfbdff00012fff000176908eff76908f80032fff308003048080929f000176908eff000176908eff76908f80032fff000176908eff000106f9eff0ff06f9eff1800376908eff76908f80032fff7690bf8005048080929f04f690d1a00702e5dfbdff06e5e080a007018aa081e703efffbfe8052df700012fff000176908eff76908f80032fff30800306e5dfd09f06e5e080a005018aa0afdf018ed3d898030b96cfff1af6a0e00902e9809f0feca0be0f01bfffe10988ae820d1ffffd01dfffe00517ffff188080030780810d93bd051ccb55e10316a102ec93010d8f3ffe070ea51bb60518eb279205).1
set_option maxHeartbeats 0 in
theorem good108 : sharpCheck [] 64 [3181, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 3182 packed108 = true := by decide +kernel

def packed109 : SharpCert := (decodeCert 64 37592 0x103b4d100010fffdd0fffde0307ffdf000110809f000126f08126f082031ffffd1ffffe034100013ca8e33ca8e4032bfb9f27bca20126f08100013ca8e3000102a5d6bb02a5d6bc0325d6dd25d6de0330ebdb02d4e2dc0101949385019493860302a5d6bb02a5d6bc0325d6dd25d6de0330ebdb30ebdc033ca8e36d94c0052bfb9f00016d94bf000105dfbffd05dfbffe0301949385019493860302a5d6bb02a5d6bc0325d6dd0cc0830103b9e9c100010aa0bdf7000143d68f9f43d68fa00303b9e9c10ddaa7ba0525d6dd03dfc0a0056d94bf0192eb9e052bfb9f01998fe00526f081018f9486071ffffd72eba0074142030fffdd1080a00507ffdf1880800503b4d10bb4b20547ed00010fffdd0fffde0307ffdf00017d7e031ffeff1fff800310809f000126f081000125d79f25d7a00301998fdf01998fe00326f08157abb5031ffffd46f0800541000146efff000102a9b9c702a9b9c80325d79f5181b7010190afb7000102a9b9c7000102a0bfdf000104c0fdf904c0fdfa0303bf809d0de1ac9f0104c0fdf9000134f8f08134f8f0820303bf809d07fffe980502a0bfdf05dfbffe050190afb7189c92ae0130b7f28730b7f2880307fffe9707fffe980303b0ef97099bc5d90302a9b9c705daa8e00725d79f03dfc0a00701998fdf000117fffc9f00010ddceea4b100010efdfd909f1cdaebb4d20502a0c0dbf701f1cec9e6840102a0c0dbf702a7dab9b80305d7bfa4a711e8c3bb830507998fdf1f998c800546efff03d1a79c074146f0c2050fffdd1080a00507ffdf1880800503b4d1000103e3cd03e3ce0302a5d6bb02a5d6bc030192eb9d0192eb9e0312eda112eda203198dfd000102a5d6bb02a5d6bc030192eb9d0192eb9e0312eda179bff40105dfbffd05dfbffe0304ccd4df04ccd4e00312eda155a08e03198dfd2bfba00526f0ff3ffefe051ffeff000103e3c703e3c80303b8c1df000102a0bfdf40ae9c0102a0bfdf02a0bfe0030190afb7029e8db50102a9ba891b8dc6ee0103bee9a10b948dee0108fddf9f03f197ee0108fddf9f08fddfa00338b7f09f41b5cfc00505daa9a1099992c4050192eb9d06ed94c0092bfb9f000103bee9a101b6be85d50134f986fd34f986fe0303bee9a104dfccce0302a0bfdf1c9fa99501019492ff0001029dd6bfbfff029dd6bfc0800307bfc88fff07f6b98e8c033becc2ff40c6ba990303e4bcff0ad7f9820946efff04abad80071bb4d15fba9b0547ed0bfca00701dde705daa807).1
set_option maxHeartbeats 0 in
theorem good109 : sharpCheck [] 64 [37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 37592 packed109 = true := by decide +kernel

def packed110 : SharpCert := (decodeCert 64 1524 0x110b300013ffd3ffe0310b310b40304cb19c6013ffd3ffe0310b3000108edd508edd603048cff000108edd5000107928700010792870792880308edd50fffde05048cff0cfad60503f2df000108edd5000141420307928700014142030792870792880308edd50fffde05048cff00010792c900010792c90792ca0308edd500011bbcdf1bbce00341000104c39d000104c39d04c39e031bbcdf1ffffe0541420307928700011ffffd1ffffe0341000126f081000101998fdf000133df810001048d9ef7048d9ef80333df8133df820305dfbffd06939f800503dfc09f03dfc0a00301998fdf01998fe00326f08101bfffe2051ffffd46f080054142030792870792ca0508edd51080a007048cff148da00703f2df10edb60704a499000110809f00011ffffd1ffffe034155fca6014142030fffdd1080a005048cff02809a8d017d02eda797011ffeff1ffffe05148d9f19c8ce0303f2df2ccbcc0101f7ffdf01f7ffe00304a4991ca49a09039be50fbfe00910b31dae0304cb158005129100010fffdd0fffde0307ffdf000110809f00011ffffd1ffffe03411dffe40126f081000102cf90e702cf90e80301998fdf00013bdbff00013480813480820305a3e3fd05a3e3fe033bdbff0391a4a90303dfc09f04e4f3fd01048cfdf72388e2ed01048cfdf7048cfdf80305d7e3ff0391f9c4ed0144afa6bd44afa6be033e948abf3e948ac0033bdbff00012fff308003079ccc8fff079ccc90800319bdd1eb00012fff0cbbbca0ce012fff30800303b0d0dee7058ec197ec010485b9838307b68a91ec074496ae935dd480800503dfc09f0dfffe980901998fdf05b4ac800726f08101bfffe2051ffffd46f080054142030fffdd1080a00507ffdf1880800506b9970eb8f8050186e701cb88030ea5000107cea507cea603028d0001148d9f148da00303f2df0abccf01148d9f42c1e70101998fdf01998fe0035afd9f5afda00303f2df1880800507d0b30bc3940516dd2792070cf9348c09).1
set_option maxHeartbeats 0 in
theorem good110 : sharpCheck [] 64 [1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1524 packed110 = true := by decide +kernel

def packed111 : SharpCert := (decodeCert 64 824 0x104ff000104ff05800304b5000106a9000107b1000109b500010ddb17920507cd00011291000107cd19e005018f0001049b0001129100010ea50ea603028d00010ea50ea603028d028e0316dd18ec050cf91f8c0533000107bf00010fff10800304ff000108bf000107bf000109b509b6030fff10800304ff15800704b5000114ff000114ff15800304b519b60506a900011fdf1fe00307b100010ea50ea60301d900010ea5000123b123b2030ea50ea60301d910800509b51aa7010ea50ea6030b8f1598030ddb18ec0708dd000109b509b6032fef2ff003049b00332c801102ef000114ff000109b509b60314ff158003129100010ea5000123b123b2030ea50ea60318eb279205109d37b00747000134bf000101dca100010196c7000109b4b9000168a48300011dbbc70185dfcc0509b4b909b4ba031ffffd29b4b80516e9b716e9b8030196c702ae990303fcbf00011ffffd1ffffe031bfcbf1bfcc00302f0d50883de0749b301eef00309b5000103fcbf03fcc00327d9000103fcbf06a3c20103fcbf03fcc00327d904a49a0501b68d0001e5d703c3c00734bf029a980703b737f805018f000114ff000114ff1580030fa300013bcf3bd00314ff000104e08104e082033ffd3ffe0314ff1580030fa324a405109b000107fbf3000101a7f300010ad4ff0ad580030edc9700010edc970edc980307fbf3000116d88b16d88c0301a7f31880800704c4bf00011aba9f00010ad4ff000107ffdf07ffe00321e0df000129e0bf29e0c003058fa110a9c80107ffdf000101fe80bf01fe80c00307ffdf07ffe00321e0df000101fe80bf01fe80c00329e0bf29e0c003058fa12eefe20715aafd000107ffdf01caa0ef0102a0bfdf02a0bfe00304f0d09f04f0d0a00307ffdf07ffe00326f0810001048f90c9048f90ca0315aafd449ae0070ad4ff46f080090edc97000101fe80bf01fe80c0035dcbf75dcbf8030de8a741d3e00903afff1198a80904c73988093f29c819).1
set_option maxHeartbeats 0 in
theorem good111 : sharpCheck [([37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],37592), ([1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],1524)] 64 [823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 824 packed111 = true := by decide +kernel

def packed112 : SharpCert := (decodeCert 64 128 0x107cd0001018f0001049b00010cf90cfa0333000106af000107b1000108dd0001049b0001129100010cf91f8c05331b900b02ef0001109d109e034705f90103b703b803018f000114ff1580030fa30fa403109b109c0304c704c8033f003d00010dad000110c5000110c510c603129100010ea5000123b123b2030ea50ea60318eb2792050dad308607058700013bcf3bd00314ff00013ffd3ffe0314ff15800312910001029fff0001029fff02a0800302d2b100014116b6df014142030fffdd1080a00507ffdf0ed9b703029fff000110809f00011ffffd1ffffe0341000126f081000102a6dcff02a6dd800326f08126f082031ffffd46f080054142030fffdd1080a00507ffdf000126f0ff5cf6e501018dcd9f018dcda003018081e1018081e203198dfd0001018dcd9f00010cf2b0f70cf2b0f803018dcd9f018dcda00301998fdf02a6dd800526f0ff0186c5be051ffeff000111d9d3ff11d9d4800317fffc9f17fffca00307dfffdf099da1ec0317ffff5ef08007029fff1aa0800702d2b104f58f0501c6e506b9980746e9000117ffff18808003029fff00011a9fff1aa0800304e081078082053ffd0186e8050ea50001029fff02a0800305aea505aea60318eb27920512b539c8073d12f407018f0001129103aa0105c9000114ff000114ff15800304b9000109b509b60314ff000109b509b60314ff15800304b919ba050dd700010ea50ea6030b9300010ea51ef5011ccb1ccc0323b123b2030ea50ea6030b9319ba050dd718ec0505c92cdc0907e3000109b509b60314ff000109b5000103d90d840132ed32ee0303d903da0309b50d900514ff1eb60512910005c9000109b5000101a5d901a5da0336c700010196c70196c80306ed9506ed960312eb00010780810780820336c749b40509b53ffe0514ff01a89e0109b5000108edd508edd60307ffdf07ffe00305daa715da9f0110809f00010d8c81018eeeff010d8c810d8c82031ffffd2d8c800541000101d8caff10f2a5a4012d8bff0285d78005412398bd030fffdd1080a00507ffdf02dc95970125d79f25d7a00301b2f3df0ce4bdca011fb2efff1fb2f08003458bff0299cfae0505daa71ddaa80701e5d707c0800514ff0196a60504b9000101dca1000107b6c907b6ca0309b50019b901ff92070dd7000117ffff1880800307e79107e7920305c936920b07e334c00906d526960901ad000126ff27800314ff000126ff27800314ff1580031fbf000101ddbd01ddbe03118d000101bba1000104c581000117ffff1880800304c58104c58203229b000117ffff1880800304e79d04e79e0301bba106a2c007118d01ccb00565b100010798ff079980035bbf01d2800708833cc4073b000f0001ef17ee1d).1
set_option maxHeartbeats 0 in
theorem good112 : sharpCheck [([367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],368), ([383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],384), ([8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192), ([3181, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],3182), ([823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],824)] 64 [127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 128 packed112 = true := by decide +kernel

def packed113 : SharpCert := (decodeCert 64 44 0x10f00010f10033700013500014100013500010900013b00010f00017d00011b019a0502a1000102a102a2033b000102ff03800302dd02de030f02ee0737000135000102ed02ee036d6e0341000102ff000104a1000102ff07a20502ed05ee0501af01bf0335000104b9000104a100011700010bed09a50104a100011710a80704a108dc07039907d4050902bc0f1700013b00010f00013f4003595a0373000101ad000102a102a2033b00015900017778030bf90bfa0305c305c403595a0302dd03b8050f02ee096d0001595a0302ed02ee036d6e0341000103c7000112b512b60359000112b500013ffd3ffe0314ff000104a49901c5850102dbe7000138d4d700011a81ff00016d80ff05f9b6ce0165f08102a5c7da093ffd07c0800714ff1580031291000126f08101edac0101998fdf000101998fdf01998fe00326f08101bfffe2051ffffd46f0800517ffff1880800306b99708878e0301adf901d29d0312b539c8075913900502ed03c80501af04f8053500010293000110a7000110c5000104b9000104b904ba0310c5158005129100010ea5000103cd149e0118fd18fe0303cd03ce0323b12780050ea50ea60318eb27920510a7338007028d000114ff000114ff1580031291000117ffff1880800304f2b104f2b20301c6e505c9b50346e946ea033ffd55cc030ea50001079ccd079cce0331d731d80318eb27920512b539c807029314ca07039905ae0509001702d40f1d001d02d413).1
set_option maxHeartbeats 0 in
theorem good113 : sharpCheck [([73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],74), ([127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61],128)] 64 [43, 37, 23, 19, 13, 11, 7, 5, 31, 61] 44 packed113 = true := by decide +kernel

def packed114 : SharpCert := (decodeCert 64 262112 0x10effff00012b9ac5000122d4bd000122d4bd22d4be032b9ac54def840510fffd00014def8300014def834def840310fffd5eef82050effff4b9ac4074100013c9ac354a2d0010effff00017290dd000122d4bd000122d4bd22d4be032b9ac500015ee7df00010e88df00015ee7df00010e88df6cf0c0057290dd00010e88df00010e88df0e88e0037290dd018099be0522d4bd00016cf0bf00016cf0bf6cf0c0037290dd00010dfffe970dfffe98037290dd02a3a4ab0322d4bd0281d5dc072b9ac502acf0a20b10fffd00016cf0bf00016cf0bf6cf0c0037290dd000103bf809d03bf809e0302a0bfdf02a0bfe00303dfc09f03dfc0a0037290dd7290de034def83000134dc81fd000128c5fc8128c5fc820334dc81fd34dc81fe033da28281000101b183efdf000101b183efdf01b183efe00304ab8dbcff000101b9948eff01b9948f800304ab8dbcff04ab8dbd80031bdea48700012fff71dd8dc2012fff30800308909f9f00012fff30800308909f9f08909fa00301b183efdf00012fff00012fff30800308909f9f00012fff00012fff30800308909f9f0890cfa00501b183efdf01b994bf800704ab8dbcff00012fff26bff9b3012fff30800301b9948eff0186f9e9ed012fff01a4f69ce0b2012fff1387fbc40301b9948eff01b994bf800504ab8dbcff05e4a1fc80071bdea487068080a0880b6e81dff700012fff000107efffffff07f0808080032fff30800308909f9f00012fff0488a1dab6012fff30800308909f9f0890cfa00505dc91acdf24b5cc85c7010189e083ff06ee8280800971fe83ff07d7efb4e00b1fbffc810191be80820710fffd02bdf0a0090effff01dfffe00b414b9b86070fffdd1f80a007).1
set_option maxHeartbeats 0 in
theorem good114 : sharpCheck [] 64 [262111, 131071, 9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 262112 packed114 = true := by decide +kernel

def packed115 : SharpCert := (decodeCert 64 131072 0x144849300012b8ecb00010e88df000113d1bd00010e88df21da9e054484930001448493448494032b8ecb7d9bc00761ecff0001019c8bff000105dfbffd05dfbffe03019c8bff02dffbc50302c3b49f03dfc0a0056f92df0001078bda81000104c0d08104c0d0820305dfbffd05dfbffe0303bde681000121da9d87000105dea682ff05dea683800321da9d8721da9d880301dfffe3f70281da8180051ddea2811ddea282030190ecfd0bdaad820761ecff01e18bed050effff000115c7a5ff000115c7a5ff15c7a6800313f69dff000114c0a5ff00011cd499ff000102aae0e700010a87bf9700010a87bf970a87bf980315c7a5ff000109e8dffd00012986b9ff000115c7a5ff48b6bffe0713f69dff00011fcee597000148b6bffd48b6bffe0313f69dff33c583980514c0a5ff6784a4800d1080abff00014afce7ff00011cd499ff000102aae0e7000169fbe2e769fbe2e8031fcee59701ebe494d001419488810001029080ddff029080de800310bffdf70001048dbe9c870389fba6d9010186e7ffe70186e7ffe80302a0c0dbf704cc87dbc2010186e7ffe70186e7ffe80302a0c0dbf703a3b8bab603048dbe9c8706adfef880054194888104df92a2820709e8dffd000101de9ed8809f01de9ed880a00318da9ffff718da9ffff8030186e7ffe700010188ecfffcff0188ecfffd800306ef93808109df9ad5e60509e8dffd49bbd8a8033ecddfff0189cac8800713f69dff000103bde5a487000103bde5a48703bde5a4880301b9d4dae70b89ac96900133c5839705aaff82880724c0d1ff01c281b8800d0394b5fd000102d598e1df02d598e1e003798cc09f000102d598e1df000102d598e1df04cab4a28703798cc09f03cea5a2800501b7a9f9ff000104eb9a80ff04eb9a81800304e599bfdf000107ffce8085000107ffce808507ffce80860304e599bfdf0ce4e7bfe60502b0b6ba9f0795cffa80050cb29fff000103e4b280ff03e4b28180030186e7ffff049dfdaec30105a2b5fefd05a2b5fefe0303e4b280ff049eafd3ba030186e7ffff0186e880800304e599bfdf05f5b298a30102bce8da9f08a8ea9a800715c7a5ff0001448493ffff44849480800370c5e39a8f02e2c0c18dd4014aedb2a5ef01bbb395c080053bcba5fd04b5e9f1a70b0ccb9a815ddde6800d17ffff01f7ffe00b).1
set_option maxHeartbeats 0 in
theorem good115 : sharpCheck [] 64 [131071, 18541, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed115 = true := by decide +kernel

def packed116 : SharpCert := (decodeCert 64 262112 0x10effff00016f92df00010e88df00010e88df0e88e0036f92df7d9bc00550ed8101bfffe20510fffd019fc1e20121da9d21da9e036f92df72ce9e0350ed8149ccc201019c8bff019c8c800302c3b49f000137bec28737bec2880304c0fdf9000148b6bffd48b6bffe0377ffff000108e8e7fff708e8e7fff8030186e7ffe7000108e8e7fff726a2c2a4b6010186e7ffe709efcfffe0052fff000108e8e7fff720adb8bdc8010186e7ffe700015a85f883ff5a85f8848003018d8cfffeff018d8cffff80030188ecfffcff0195f5afd8dd032fff09efd0afe00706ef92d08107f5faffea0748b6bffd01fdbda0a40377ffff02f68b92033bffc0813cf7c0820505dfbffd0aa0bdf805019c8bff0001068ee885ffff000101eff0ffdeff000105d0afc0a0f705d0afc0a0f80301eff0ffdeff01eff0ffdf800306f8f781ffff02ccfdfbcca50105d0afc0a0f74d82dea9a2f30144b6c2f0c08744b6c2f0c0880305d0afc0a0f70fe8d2a1d9960301eff0ffdeff4f96aceaa7b40105d0afc0a0f70194e199fce19f0101eff0ffdeff07c0a0bffff80506f8f781ffff0eb997c1fff807068ee885ffff0ef7d087df800702e690a8809f08f4f8ae80a00511a891bfdf1be6b7f3950337bec28703dea6a3b7030bbcc9f712b8a2d50302c3b49f05d2fcbd0501bfffe10483b4820510fffd61ed80050effff63c6cf0541000121da9d21da9e036f92df6f92e00361ecff61ed80030effff3a92c7010e88df000102a0bfdf02a0bfe003019c8bff019c8c800302b5abbf000107fffe9707fffe980303bccbdf03bccbe00302b5abbf03a29c98030e88df02c3b4a0056f92df000103bf809d03bf809e0302a0bfdf02a0bfe00303bde681000127bec3ff00013fc5dfff000121da9d8721da9d880378fbbff778fbbff8033fc5dfff3fc5e0800327bec3ff6784a4800517fffc9f3fbec0a00502a0bfdf0001029080ddff029080de800303cea5a4ff0001029080ddff000103dffec3fd17af9899d201068fd1bbe1068fd1bbe20303dffec3fd068c9fe1ca03029080ddff05efffa1fe0503cea5a4ff05dea683800501da9bbcff05a8c0e2800541deffff748df9a40303bde68107db888f0513d1bd000127bec3ff0001068080a087068080a0880301dfffe3f70282ff90a50317fffc9f3fbec0a00505f1f79f09f6e5ec030e88df2999e1ae0107fffe97000106f8fbdfff06f8fbe080037f84a09f0198b5a8cb0305ffffff0dfffe98056f92df04ced3800970ecff01ee88c007413da4c0050fffdd1f80a007).1
set_option maxHeartbeats 0 in
theorem good116 : sharpCheck [] 64 [262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 262112 packed116 = true := by decide +kernel

def packed117 : SharpCert := (decodeCert 64 9152 0x5bf0101ef000103bcc7000103bcc703bcc80303b2c900014100014142030fffdd1080a0050787f700010effff0f80800310809f000110fffd00010190ecfd0190ecfe0350ed8150ed820310fffd10fffe030effff1ffffe054100010effff00017d9bbf7d9bc00350ed810180c5c2017d9bbf0a8fa2cf0105dfbffd05dfbffe0304ced2ff04ced3800350ed8101d3a2db0510fffd05a0f8d30103bf809d03bf809e0302a0bfdf039b81b303019c8bff69ef970102a0bfdf08cce99501019c8bff03bccbe0050494b3ff05b0c080050effff70ed8007410f80c2050fffdd1080a0050787f71788980577e700017d7e0310feff00017d7e0310feff10ff80030effff1fff800510809f000787f700010e88df0e88e0036f92df00010e88df13948e010e88df19f6ae036f92df7d9bc00550edff01a6f7f3010e88df000105dfbffd05dfbffe03019c8bff019c8c800302b5abbf000107fbbccbff07fbbccc800302b5abbf08b2d2a9030e88df02c3b4a0056f92df28f2f8890114c0fc8114c0fc820305dfbffd078ea9b90304ced2ff04ced3800310ef81000121f9c5ff000104df92a28100010186e7ffe70186e7ffe803029080ddff000102d996c4954babb9b8d70102d996c49502d996c496030186e7ffe7000132ed8bdd9776aeaaaeb001529ff5dbe901858d81b9820503dffec3fd03dffec3fe03029080ddff05efffa1fe0704df92a28106ef9380820548b6bffd05a7c8e2800542d6ffff64d0c6800504dfc28107fbdad7033ffefd01d5e7aa0910feff000105dfa981000105dfbffd05dfbffe03019c8bff000105dfa98100011aa0bbff1aa0bc8003019c8bff06fbb582050494b3ff0b8fe9820726889701f787f80977e71880800706ef910eeef20701ef06f182070eff000103b2c9000117ffff0006ef911eef920501ef00010effff1ba58c0316efff0001018cfbcb01f4a4da010effff000103bf809d000104c0d08100010fdfd0df01d9acc50104c0d08114a0a0e20503bf809d07ffd0a00502a0bfdf05dfbffe0502f2cfdf000137beefff37bef0800307ffd09f0dc192dd0305938fbf0ac1c3cb035ee7df00010fdfd0df000178b887000178b88778b8880337beefff38b7a888050df1c7bf1dd198a00501ee88bf07a58fb90716efff01b2ebcc071897000151cae700013bb0e3000102bdf09f02bdf0a0030effff000102a0afff000107ffd09f00010dbfa0df00010dbfa0df0dbfa0e00302a0afff000174e49fff74e4a0800302a0afff04e2d1e10307ffd09f17dfa1800702a0bfdf00010dbfa0df0ed2b69c010dbfa0df3ec1cbe60302a0afff25eab2970104c0d081000132f099ff000103b791eddf01d79cb1ce0132f099ff03ea8287e00514ffc0ff02d3afa1f1013dbfa5810185af80820705dfbffd1ec7f3a00905bfbfff128080800917889701b383e40977e700015ee7df00010e88df00013cd2ef00015ee7df00010e88df01a9c3b00744849300016cf0bf6cf0c0034484935981a50351cae704acaa010195cefb0195cefc0362b0e302e4f0a00b06f1811ef182090eff03c3ba0714e101fdad01229b00014100014142030fffdd1080a00507ffdf00012b9ac52b9ac6037d7e0310feff00017d7e0310feff10ff80030effff1fff800510809f0007ffdf1880800507b6ff0fb6e00501bf49ae0b).1
set_option maxHeartbeats 0 in
theorem good117 : sharpCheck [([262111, 131071, 9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],262112), ([131071, 18541, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072), ([262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],262112)] 64 [9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 9152 packed117 = true := by decide +kernel

def packed118 : SharpCert := (decodeCert 64 1472 0x125d100010299000127eb27ec0320810001208120820301bf000101ef000101ef01f00323e107e501229b000145fd45fe0301bf49ae0907bf000130df00015cb10001018d91018d920310ef000113bf000130df00015cb1000113bf0001018d9101a0d20510ef01b1c20914e10001019e8100010299c30001019e8103b7c60514e101b2e4050299000141930001419341940310ef000102f1b502f1b603419300011eadfd1eadfe03419301cdbd0310ef0198a20516fb69800720810001028683000113bf0001019e81000101f501f60303c8bb0001028683000105cebf05cec00313bf000105e1ff05e28003019e810780820916fb00010fffdd0fffde0307ffdf15e5ec0110809f00016cf0bf6cf0c00301bfffe101f6c7c9031ffffd2dd0e1034120cd85010fffdd1080a00507ffdf1880800506adfd0eadde0568ff01edb703208103eec40b01bf0007bf01de801104d700014b9100014b914b920303dab504a5c80502dab9000101f5000101f501f60304a5c7000101f5000117fe8916dbf40101f5188080054b91000117fe89000117fe8917fe8a0301f500010bfefb00010381830001038183038184030bfefb0f80800517fe895994860101f523fefc074b9118cb920703dab504a7be0702dab90781f8073ffd039ab80504d704d80321c1000106b1d70798c70109a6e70c908f0116efff16f08003018fff000110fffd10fffe030effff0f8080030dc997000104edcd04f2fc011b92af03bb91b10101c6e3df01c6e3e00359dbff59dc800303dfc09f03dfc0a00301db929101db92920304edcd1ffffe050dc99712b6e60509a6e700010dcd8f00010dcd8f0dcd90030bc8bf000102c09f16bdb0010dcd8f01e3ec8a010dcd8f1680c2030bc8bf000104c0fdf904c0fdfa030585e3fd0585e3fe0359dbff59dc800303dcffff03dd80800302c09f02c6b5f40701f6efdf0292c5d009018fff1880800706b1d710e8c00701b4c107e69a050ea50185ae11).1
set_option maxHeartbeats 0 in
theorem good118 : sharpCheck [([9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],9152)] 64 [1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1472 packed118 = true := by decide +kernel

def packed119 : SharpCert := (decodeCert 64 8192 0x101cacb00017fd102ca9e0501cea501cea6034ea9000101cacb000102cdf7000102999300010299930299940301cacb0001018fff0190800303e3df03e3e0037fd105fa9001018fff019080030299930001018fff1ba9990116efff16f08003018fff02e2a50302999303a9940501cacb000116efff000101e1f700010a9d8300010a9d830a9d840301e1f70bfefc0516efff18d1f805018fff00010a9d8300010a9d830a9d840301e1f700010a9d8300011481810001148181148182030a9d831e9e860501e1f70bfefc0516efff46dcee017df7df7df7e003018fff23fefc0903e3df1be3e0077fd104e3b20701cea506b1d8094ea904e6ee0736fd000102999300010299930299940301cacb00014142030fffdd0fffde0307ffdf07ffe00303e3df03e3e00302cdf7000124afcf00011bcfad14a2b30124afcf3ffefe051ffeff000144a4ef000101b7a6ff0285eab00124aed10001058fa0dd0001058fa0dd058fa0de030ab7c29d09aad4dc0101b2b7f700011c97a983000119b8e0ff000119b8e0ff349d95e20307c9e281000144fbbf870998e5850119b8e0ff000105dc88c7f705dc88c7f80301f0add88f02b8efeedc0307c9e28165fe828a0715fffef93782c1fc07058fa0dd0001059fffcfff059fffd0800301ce81ffff01ce828080035eb4a08701cddbe8e00301b2b7f708abea930121a6c9e122d981da050ab7c29d2d90c3f80905f99c8115bffefe077d00010dffd3f300011c97d4ab000120b6ad9920b6ad9a030dffd3f32a97a8a00501c6e3df000101b2b7f700011c97d4ab000119b8e0ff000119b8e0ff19b8e180031dca8ca33782eda4050fc6b7d32d90c3f80705f99cff15bfd4d4071ffeff02bffac00b1eb1d762e0a8070185a707b7800908ff018ea807).1
set_option maxHeartbeats 0 in
theorem good119 : sharpCheck [] 64 [8191, 3301, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 8192 packed119 = true := by decide +kernel

def packed120 : SharpCert := (decodeCert 64 2162 0x101bf01c00307bf000110ef10f00336fd03f00101bf000101ef01f0030eff000101ef000101ef01f0030eff10f00536fd00010eff0f800336fd36fe0301bf47be0707bf3ffe0704d7000104d704d80321c154ce010185a70185a80308ff0026992f9a0507f5000147ed000103e3df00011e9e851e9e860301e1f701e1f80317ffff1880800303e3df068e890303d39f07b7800508ff000101c09d01c09e0310809f000101c09d01c09e0341000101c09d000101c09d01c09e034101c0e0050fffdd1080a00506efdf000101c09d00013ffdff3ffe80037d7e031ebee11ebee20301c09d11dfa40310809f0891f80101c09d000104b7a49d04b7a49e0303f7a4a103f7a4a2031ffffd26dab003411bddfc010fffdd11c0be0706efdf18b09e07018fff000101c09d39e2ab013ffdff3ffe80037d7e031ebee1000101bfffe101bfffe2037d25c5fc01018081e100014689ff00014689ff468a8003018081e101c68be2053ffdff64a898014689ff000102a0828702a08288030dfffe970dfffe980301bfffe1028689e2057d01c080e0071ebee11ebfe00501c09d1fff800510809f28b798014689ff000102a0828702a08288030dfffe970dfffe980301debfc102a4c9c20501c09d000107effea107effea20303c8dbbf000109b1b7c109b1b7c2036ec8dd000109b1b7c100010ddffbff27d8f3810109b1b7c11791b3c2056ec8dd0aa080a00503c8dbbf04b7a49e0501f19abf000107effea12ff5c7840105b9f5ff0da9f4a2054689ff0001018eee809f018eee80a00301dfffdf07dfffe00941000109b1b7c109b1b7c20304b7a49d04b7a49e0301f19abf00010da9f4a10da9f4a2034689ff0186d39cb50101e080a10497a4e2070fffdd24e1fc0707ffdf19c09e0703bcc7000110ec9ae510ec9ae6030483b71fc0800b2e8f7efe077d36ce0b).1
set_option maxHeartbeats 0 in
theorem good120 : sharpCheck [([8191, 3301, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],8192)] 64 [2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 2162 packed120 = true := by decide +kernel

def packed121 : SharpCert := (decodeCert 64 128 0x103c700012081000101bf000101bf01c00303f7000101bf01c00303f703f80303c729820904d7000104d704d80307f500010ccd0cce030e8100011acf1ad0030bc9000103c70001229b000105b7000105b705b80303c72b9c07269929e20507f5000105b7000105b705b80303c7000114e10001229b000105b70001078f000109df09e003078f07900336fd000136fd36fe0305b743c60703c73ffe092e8f3790077d0003f1000125d10001229b000105b7000109df09e0033e8d01c60105b743c60503c700014181000110ef00013caf0001418100017db17db20310ef018ea20714e10001229b0001018ea1000165ab0001018ea101f3ce0536fd01c5a00505b7000109df000109df09e003078f000109df000103b2c9000117ffff1880800306ef9106ef920309df03bcaa05078f10f00536fd00010fffdd0fffde0307ffdf07ffe00306f8f106f8f203078f00010780810780820336fd3e8e0505b74da60903c70191f00d32ff0183ee0b01bf0003b501a1d0010189ff000112c768010189ff000112c7019cc80502d6970001029fff0001029fff02a080030285c1000117ffff18808003029fff00011ffffd1ffffe0317ffff00010486f8fb000105ada7a5000104dfe7df04dfe7e0031ba7d3ff000102809ddefd02809ddefe031dff871dff880301bff8a897158aa4bd8d012087bbdf01dfffe3f8051dffde9f39a7b2a0051dff000144e79fff44e7a0800339a7d09f7de1f0d60301f7ffdf0bacbe8209029fff1aa080050285c104a5c20501ed9d0692e0071baf03b2ea0106ae8f06ae900341810001129d9f00010ae08100010ae0810ae082031ffffd2ae0800505e2df000121da9d000121da9d21da9e036f92df0190ecfe0550ed8150ed82031ffffd1ffffe0305e2df05e2e003129d9f18808005029fff17f3a60105c9acdf00010bfde2ff11c78fe00550ed8102aabec5031ffffd3ee18b0305e2df4089930176cfdf76cfe00314bd9f1aa080050189ff00010190ecfd0190ecfe03018c96ff018c97800303c591198cb2090188e305d7f60d078942c817).1
set_option maxHeartbeats 0 in
theorem good121 : sharpCheck [([1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],1472), ([2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],2162)] 64 [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 128 packed121 = true := by decide +kernel

def packed122 : SharpCert := (decodeCert 64 131072 0x1099ef700010dc28d0dc28e03099ef7099ef80302a6cd0001099ef7000104cd9b04cd9c0308f4f108f4f203099ef7099ef80302a6cd0bc5c60504bad9000112ebff12ec800341000109eaa109eaa2030d93fd0cc5ac0112ebff1ffffe05414203099eb5000105a9f100010d93fd0d93fe0305a9f105a9f2030dc28d12ec80054100010dc28d00010bc3c30bc3c4030d93fd0d93fe0305a9f100010bc3c30bc3c4030d93fd00010bc3c300010bc3c30bc3c4030d93fd18d7c20505a9f112bdf0050dc28d12ec8005410dc2d005099eb5099ef80502a6cd000141000108f4f108f4f203414203099eb5000104cd9b000112bdef12bdf00304cd9b04cd9c0308f4f10dc28e0541000104cd9b04cd9c0308f4f10cfdb50112bdef12bdf00304cd9b1f89830112bdef000101d2bdd101d2bdd20304cd9b178b8c0508f4f10dc28e054108f5b405099eb5099ef80502a6cd0bc5c60704bad91080a009038fdf0001099ef7000105a9f100017d7e030d92ff0d93800305a9f105a9f2030dc28d12ec8005099ef7099ef80306e1a7000112ebff12ec8003411ff0b4010d93fd00010d93fd0d93fe0312ebff1ffffe05414203099eb500010dc28d00010d93fd0d93fe0305a9f108e3ba010d93fd0790bff4010d93fd39aa950305a9f112bdf0050dc28d12ec800541000105a9f124e5850105a9f105a9f2030dc28d769aaf010d93fd66a9960101cd93df01cd93e00305a9f1000104cfbad704cfbad80303b0c3bf03b0c3c00305ffffff07bfa7960301d2bdd101d2bdd2030dc28d1ffffe074112ecc207099eb516e1860706e1a71080a007038fdf1390800704efff1880800b).1
set_option maxHeartbeats 0 in
theorem good122 : sharpCheck [] 64 [131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed122 = true := by decide +kernel

def packed123 : SharpCert := (decodeCert 64 1628 0x10b9f0ba0031bdf00014cb308c0014cb34cb40318fd00010780810780820318fd18fe030b9f55960101ccaf01ccb0034cb3000103d2a1000103d2a103d2a20306b3cd000112ebff12ec80031eb3cd1eb3ce034cb30ad2a40718fd000103d2a100014142030fffdd0fffde0304adbd04adbe0303d2a103d2a2030798ff0aeba2050b9f70d2071bdf018cb2091187000165b12ae3010b9f000104e79d000112ebff00012698a12698a2030d93fd71d98e012698a101d3c3e5b40132abff8132abff82030d93fd33aca00512ebff1ffffe051ce79d2fd39e0501ccaf06b3ce0570d101a191031bdf000102a6cd000102a6cd02a6ce0304bad90001414203099eb5099eb60302a6cd0001414203099eb5099eb60302a6cd02a6ce0304bad906e1a805038fdf000106e1a70001099eb50001410001414203099eb5099ef80506e1a70fffde05038fdf09f1880504efff0007bfff16a1880b1187019dba0915c10001049085000101d2c1000109eaa13899e70109eaa12492a4031a9db500010189dcd90189dcda031a9db51a9db603049085000163cd990001268fbf18d2a80163cd990189dcda051eadbb0181fad60501d2c129eaa009099ef70001768b89768b8a0307dfc50dcbbf850107dfc507dfc60305e2c700010296f4d90296f4da0330a5d130a5d20301a3cd9501a3cd960363cd9901b4bafb0108e8efd908e8efda031ffffd0183cd9805099ef716e1860709f187000101bcecd701bcecd803019ddd05a4c6a4f20108f99c9f0afaa9e4030197faf50197faf6030bb8eb25c9920d0cd94f8409).1
set_option maxHeartbeats 0 in
theorem good123 : sharpCheck [([131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 1628 packed123 = true := by decide +kernel

def packed124 : SharpCert := (decodeCert 64 104 0x111120302ed02ee0301ef0001019b000103b5000101d1029b01019b0001019b019c0303b5000101d106a407470001019b0001019b019c0305870001019b000115c115c2030cd90cda03019b019c03058706a4054706ec0702ff01850104d1000104b9000133bb37f60501d1000133a300011bdf1be00326c9000101b8e301b8e40307a49f08aae00342a942aa030cd933a40504d1000101fbbd000179b3000101b68d0283930102a5d502a5d603029dcd06c8ce0901d139c80747000112a912aa0309b509b60304b9000104b904ba030ccd000109b500010b9f0ba00312a900010b9f08880118fd00010b9f249e0512a91dca0509b51be00504b900011bdf1be00304b904ba030ccd1abe07229b0006eb3a900911000109b509b60304b9000104b904ba032ee9000126ff00014cb3000104e79d000134cb000134cb34cc0304e79d059bea0501ccaf06b3ce054cb34cb40318fd028ec60134cb00010dba970dba980317cbb3000124f2a924f2aa030d93fd04d7b8010d93fd0d93fe0312ebff1ffffe0517cbb317cbb40334cb1880800507808107b4ce0518fd0198f20326ff018cb20733a35aa40506fd3aa20702ed09ec0b01ef0bdc0d17028805).1
set_option maxHeartbeats 0 in
theorem good124 : sharpCheck [([1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],1628)] 64 [103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] 104 packed124 = true := by decide +kernel

def packed125 : SharpCert := (decodeCert 64 4194272 0x114fff0ff000104cd9287000177fd97000105ffa0df000104cd9287000177fd97000105c58f9f05c58fa00305ffa0df1da6c0dd0707bfffff000177fd97000105ffa0df00012097b287000177fd97000105ffa0df278ed0800707bfffff0eb79df80702a082870001088fd4ff000106caaeff000114fff0ff000104cd9287000119cd838719cd83880377fd97000105c58f9f05c58fa00305ffa0df0001088fd4ff0001088fd4ff088fd580031bca9fff000104cd928700017096e2877096e2880377fd9718edfeff0105c58f9f15c2e2fa0305ffa0df2f9ea5800b07bfffff00012097b28700010195b1a2870195b1a2880377fd9708acd9980105ffa0df00017599efff0001048080c29f048080c2a00303bf90eddf03bf90ede003278ecfff019ca8c0800507bfffff2eced0800902a0828738fea788112df7000114fff0ff00010bc4afff00011bca9fff00010bc4afff278ed0800507bfffff0001278ecfff00017599efff02d6d69ebf01278ecfff019ca8c0800507bfffff2eced0800502a08287000104a3bfff00014fffafff000106caaeff000114fff0ff00010190e48fff0190e49080030bc4afff000102d79aef9f000102d79aef9f02d79aefa00302c9f6fddf0001048080c29f048080c2a00302c9f6fddf04a3fffe810320f6ffff0001048080c29f048080c2a00302c9f6fddf068be4eec50106c9f7bfff06c9f7c0800320f6ffff02eaedfde00504a3bfff0001048080c29f048080c2a00302ef91bddf02ef91bde003778dffff06bdbaad800b09e08287018591c2880d2df72aa4d1800b07e9cfff00011bb2e0b900012cbcfac500010eda83ff00011ac5809f0fcaa1870105ffa0df000101ecbbd8950001259abfff0ac994840147efdaff000107efffffff07f08080800303b88dd8871aa9e6be930107efffffff000102b3cdbe87f7000115ead7fd98f715ead7fd98f80301c4b1fff88703f7ffbe80800503b88dd8870ba88dd8880503fef482f707b781db80052f9ea4ff0388e498960907bfffff00011abbf186a700011bc3cdb39f22aff3e3d30111cec1bfff000135ffbeb9c7000135ffbeb9c735ffbeb9c80311cec1bfff47cdfff9c8052ddddfffff75abdff9c8090a89ffff0188d880800f0696809f38a4a1a013).1
set_option maxHeartbeats 0 in
theorem good125 : sharpCheck [] 64 [4194271, 131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] 4194272 packed125 = true := by decide +kernel

def packed126 : SharpCert := (decodeCert 64 131072 0x109eb9f09eba0031ffeff000109eaa1000109eaa109eaa2037d00011fb0ff000109eaa100011fb0ff00013693dd3693de0309eaa1299ba2057d299ca0071ffeff29eaa00710809f00011fb0ff000129ea9f00016f92df6f92e00327d1df000121da9d05b9d8ee0121da9d21da9e036f92df0190ecfe0527d1df27d1e0031fb0ff00010b9df70b9df80302c3b49f02c3b4a0036f92df000102acf7f9000116809f1680a00303b1ade7000116809f09bfe6f80117e9fbff17e9fc800316809f1680a00303b1ade703c7ae880502acf7f905dea5e20521da9d000116809f02a2c0ee0107e9fdf707e9fdf80316809f1680a00303b1ade7000107e9fdf707e9fdf80316809f2ec7c80107e9fdf701a7e1efcb0116809f07fffe980503b1ade703c7ae880502acf7f92fee84e10121da9d069680a0096f92df03bde4f8074782df01b695c00509eaa1000102c3b49f02c3b4a0036f92df03bb82b40111c9ffff11ca80800305f4a68105f4a6820321da9d75b29a0107e9fdf701df91f30109e0828735a1d98d0107e9fdf711ca8080050696809f0dfffe98056f92df01cb9dc20527d1df000115e3b3df15e3b3e00303da98df03da98e003299ba101bfffe2071ffffd70ed80094115a79f0127d1df000121da9d21da9e036f92df6f92e00327d1df27d1e0031fb0ff02bff981016f92df000103c7ae8703c7ae880302acf7f90395dfa20321da9d000103c7ae87000107e9fdf707e9fdf80303c7ae8703c7ae880302acf7f929fceddf0121da9d069680a0076f92df01c8a484054782df01b695c00529eae170edc2070fffdd599bc009038fdf05e5fd0110ef81000121da9d21da9e036f92df6f92e00310ef8110ef82033ffefd50ee80051ffeff000102c3b49f02c3b4a0036f92df000105dea5e100010895dfa70a8de7e60116809f00010895dfa700010defa89f4ec3b7dc010defa89f0defa8a00317e9fbff25d9a4a00516809f09fda98d0505dea5e10e8a85aa0721da9d00012be1af00012be1af2be1b00307e9fdf700011defa6a71defa6a80307e9fdf70b8bdbf60316809f00012be1af00011dc3c4f771e284ed012be1af1defa6a80507e9fdf744f193800116809f0b80bcf70705ffffff0eabdfc8096f92df06ef92e00770ecff01dfffe005138fff338f800504efff37ff8009).1
set_option maxHeartbeats 0 in
theorem good126 : sharpCheck [] 64 [131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed126 = true := by decide +kernel

def packed127 : SharpCert := (decodeCert 64 26162 0x1018fff00010fffdd0fffde0306efdf06efe003018fff0190800303f4ff00010fffdd0fffde0306efdf000110809f08a0bd014153e2f5011ffffd1ffffe034142030fffdd1080a00506efdf16f08005018fff000110809f0593f1011ffffd1ffffe034100015bc09700015bc0975bc0980372fbc7000107fffe9707fffe980301cebbdf01cebbe00304b1c49f068080800701dfffdf03b79785034142030fffdd1080a00506efdf000104b1c49f04b1c4a003018081e100011185c0a128e5f4cc0105b1c68116b786a4053ffefd01c080e00536eeff36ef8003018fff1880800703f4ff0bf4e007729d000110809f00014119c3fa014142030fffdd1080a00506efdf02e99a017d000119e5dd19e5de032698a149fbb30119e5dd0e83aad20107968281079682820319e5dd23d6d9032698a13ffe80057d2699a0051ffeff1ffffe0510809f12c58f015698bf5698c00306efdf16f08005018fff000126999f2699a0031ffeff00012698a100010696809f069680a0030199e7bf0199e7c0032698a101b7f5cb037d0001018081e100010198e19f000104e79edf000116809f1680a00304e79edf04e79ee0030198e19f0680808005018081e10298e3820519e5dd000116809f1680a00305ffffff0680808003018081e100010ddffbff00010a89ffff16b5b38f010ddffbff000101a59ffaa101a59ffaa2030a89ffff17e9fc800516809f000105a4b3ff00016fed8fff5fbdf1d90105a4b3ff7591c480050ddffbff2aa69eeb010aa0809f1da4b0a007078081e11efffe820919e5dd0199e7c0052698a1000104cd83ff000101e5f6c7000104cd83ff06b2fac80504fd9eff000105a4b3ff000105a4b3ff05a4b480030ddffbff05d3929d010ddffbff0ddffc80030a89ffff000101bde7d2c700012fff30800305dbffddd7000103bbe8f18703bbe8f1880305dc808dd705dc808dd80301bde7d2c70799e7b0a0055e829fdf029be9f2a80504fd9eff228bcf800902d8e1810ca38482077d01c080e0091ffeff4698a00710809f000104cd83ff000101e5f6c7000104cd83ff06b2fac80504fd9eff000105a4b3ff000105a4b3ff05a4b480030ddffbff01f1a6f7010ddffbff0ddffc80030a89ffff00010799e7e09f0799e7e0a0035e829fdf5e829fe00304fd9eff228bcf80090388e19f0cd384a00707ffdf37ff800704e79d1ce79e0901ccaf07c3ce09).1
set_option maxHeartbeats 0 in
theorem good127 : sharpCheck [] 64 [26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] 26162 packed127 = true := by decide +kernel

def packed128 : SharpCert := (decodeCert 64 524 0x13bc3000129ed000102fa91000102fa9102fa920329ed03a480050b9f000138b738b80302becd0001729d51fa0103f4ff03f58003729d03aea40301ccaf02bece053bc3000103f4ff03f5800302fa9102fa920329ed0001018fff0190800303bcc7000117ffff1880800303bcc703bcc80338b7000116efff16f08003018fff00011ffffd1ffffe0316efff0183cf840133cfdd000133cfdd33cfde0301c3a08101f6efe005018fff1880800503bcc71bf0de0138b70585800703a3ff079980070b9f03afa00912df000102becd000103f4ff03f58003729d000103f4ff00012698a100010199e7bf0199e7c0032698a1299396031ffffd4698a00517ffff1880800303f4ff06a19c03729d04e79e0501ccaf02bece0565b10001099ef7000112bdef12bdf0030dc28d0dc28e03099ef7099ef8030ee187000101e2f3e5000102ceccc100011891e1000101e4bff701e4bff80301e2f3e5000103c7b3dd03c7b3de0302ceccc104c9d28a0733cfdd06b58badff0101cebffbff13aeb7a9a901059cb0c9c706eaf0c5c8050182bdc38f01d6bffaf60310d1f7c710d1f7c80333cfdd02d1cbbd034ad2e106aabafa0179dd9f06a9c0880b0798ff1f9980071dff03c2800708ff000103bcc7000138b70001018fff0190800303bcc7000103bcc703bcc80338b703f5800502becd003bc3000110809f00014100011ffffd1ffffe034142030fffdd1080a005038fdf000110809f00014104baca011ffffd1ffffe034142030fffdd1080a005038fdf1390800504efff0003f4ff00011092c6c900011092c6c91092c6ca0302e189d70001148fa49f000107e69fffff07e6a080800302a8fbdd0b829a99dc0112f3d0a129abf0a00704bfa8ff17b2f9a20702fa911eef920b10ef00011adeff000109eaa109eaa20305a0fd000105a0fd05a0fe031adeff29d29205099ef700010d9cf100010d9cf10d9cf2030dc28d0001299ba1299ba20305a0fd000135bdff35be800305a0fd05a0fe030d9cf10001299ba11bb4fa01299ba1299ba20305a0fd02c2cfe80135bdff000120979df920979dfa0305a0fd3adefe050d9cf13bd992070dc28d1ffffe07099ef723fdf8070889a7000141dda100010ca9d89f0ca9d8a00301d2bda101d2bda2030181dd9d01b8ec890341dda141dda2031ffffd61dda005099ef71ee5fb010889a711a8a00501e7df00010181dd9d0181dd9e0341dda1000107d6808107d68082031ffffd61dda005099ef771c8c30109f1871ba3e20503dfff639f830118c1ff00011fb0ff00010484e7d70484e7d80340da9f78cda007018fff000107d9fe8107d9fe82030696809f0001f7ffdf09c287b40507808139df820f3ffd07c0800d3bf301c8a60d).1
set_option maxHeartbeats 0 in
theorem good128 : sharpCheck [([4194271, 131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61],4194272), ([131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61],131072), ([26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61],26162)] 64 [523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] 524 packed128 = true := by decide +kernel

def packed129 : SharpCert := (decodeCert 64 131072 0x12cc28f00010f8bff02c58b0113bced13bcee032cc28f3bce90051ffeff0edfd8010f8bff08f3940126fdc126fdc2036cc18d6cc18e032cc1910181a2f1010184b2cf0001049afad100011189fbff15a4f6d20505b5f6ef05b5f6f0030f8bff00011189fbff039cae9e013cdfed000104cdfb93ff04cdfb94800301b284dc8700012fff30800304cdfb93ff00012fff10f999b081012fff30800304cdfb93ff04cdfbc4800501b284dc8705fffff0880501dfffe3f7039284c080053cdfed3cdfee030887dc9115ea90c3011189fbff19ceb8800705c582ef1cc096cc052cc19103808fce077d000103dfffc3000104b1c49f04b1c4a003018081e10001049afad100010fbbc09f13d6baf20501cebbdf0001049afad100010fbbc09f00013cdfed3cdfee0303ece1bf000104a9c1ad04a9c1ae03049afad1000108c4bbff08c4bc80030fbbc09f17c39cb20701cebbdf15a4f6d20751c4db0001049afad100010fbbc09f000103ece1bf0001049afad100010fbbc09f17c39cb20701cebbdf000103ece1bf0001049afad10cbadeca011189fbff1991d8920751c4db15f6bbae0904e081a5078081e20704b0ed0001049afad100010fbbc09f13d6baf20501cebbdf0001049afad100010fbbc09f000104a9c1ad1fe581de0104a9c1ad04a9c1ae03049afad10185c1d1fb0108c4bbff08c4bc80030fbbc09f17fffca00701cebbdf15a4f6d20705b5f6ef0784b2d0050f8bff00010fbbc09f00013cdfed00013cdfed3cdfee030887dc9134c6ebb40108c4bbff08c4bc80030fbbc09f17fffca00701cebbdf03c2ed98013cdfed000101b284dc87000104cdfbc3ff058295c9fc0104cdfbc3ff04cdfbc4800301b284dc87068080a0880501dfffe3f7039284c080053cdfed3cdfee030887dc9116a2e480011189fbff19ceb8800705c582ef1ceb87ee072cc28f05a080a40b1ffeff5bcd900917ffff64c19007).1
set_option maxHeartbeats 0 in
theorem good129 : sharpCheck [] 64 [131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] 131072 packed129 = true := by decide +kernel

def packed130 : SharpCert := (decodeCert 64 6008 0x165b136f2011bc100010493cd0001029fff05e9ef01029fff02a0800302c79d000117ffff000115b4ef000115b4ef15b4f00346989f000125e5fb000125e5fb25e5fc032780af00010198e19f0198e1a0032780af2780b0035db29f07edd4990104e79edf04e79ee0030198e19f03c2dcf0030184b2cf01f0f1df0315b4ef000103dfffc316ff810105ffffff06808080032780af000106a780af06a780b00372e78f04f9e784072698a100010ad8bbff00010887dc9100010ad8bbff12e0989205078384db00010887dc9100010ad8bbff000107c8d3b8c907c8d3b8ca032ac993b52ac993b603078384db19e39cee07059fffa516fbc082071ffffd0285e5dc0d17ffff73cd9007029fff02b2c6f5d6910165e0f3e8c901b7b7e592e60337a6b7b55187e0910302c79d1ce79e0701ccaf06b3ce070180f30594c2050bbd000101b7df01b7e003029fff7c960101b7df000103b89f00010fffdd0fffde03038fdf038fe00303b89f0481cd0301b7df04f08005029fff03d7e0050493cd000110809f00011ffffd1ffffe034100012cc19100012cc19135dce5031ffffd4cc190054142030fffdd1080a00506c7ff0001308f97308f98030bbef70bbef8031ffeff0001308f97308f98030bbdf90001308f9700011baedd00011189fbff1189fc8003059ac891059ac892031baedd24e3a603308f974bbdf6050bbdf93bcd92057d000104b0ed04b0ee03308f971785c50116fdef00010fbbc09f129bfec70301cebbdf00010887dc9100010fbbc09f4497e6b20101cebbdf1991d89207059ac89106e983f20516fdef60efe70304b0ed0e8ecc860101cebbdf00011189fbff1189fc8003059ac89106e983f20516fdef000116bbc28116bbc2820304b0ed53f3ca05308f974bbdf6070bbdf901a6bb9f0104b0ed0196d58901308f9700010887dc9109cdb19b0116f082871ef7de9a050bbdf93ffe80077d3bce90071ffeff34b6ac0710809f6ff4b301308f9700010887dc910698fac00116f082871ef7de9a053bbe976bcdb00506c7ff36c7a00701b7df00029fff0193d8a5010493cd1eb3ce0b018cb107c080071187019dba09).1
set_option maxHeartbeats 0 in
theorem good130 : sharpCheck [([131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61],131072)] 64 [6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] 6008 packed130 = true := by decide +kernel

def packed131 : SharpCert := (decodeCert 64 4832 0x11bc1000114cf00011bc13092050bbd000104ad04ae0314cf000114cf14d0031bc100014cb34cb40304ad00014cb34cb40304ad14f40314cf000104ad12c40104ad04ae0314cf18fe051bc134c0070bbd3bd0071187000114cf000114cf14d0031bc1000150e150e20314cf000114cf14d0031bc13092050bbd00014cb300014cb34cb40304ad00014cb30001238723880304c49504c4960301ccaf01d4ce034cb34cb40304ad50e20514cf46cd0104ad000101b7df01b7e0032387000101b7df00011de7b71de7b80316c89f16c8a00301b7df01b7e003238701dae80506dcf90780820504ad1fd70314cf18fe051bc128b80101ccaf01ccb0034cb300010493cd0001029fff1395a301029fff02a0800302c79d000117ffff000172e78f00012780af2780b00372e78f72e790035e989f01ddabf60504e79d1ce79e0501ccaf06b3ce074cb304e0820504ad00010690c505fdae0123870dd48f0107ffdf000110809f00011de7b71de7b8034100010298c54bd68d010298c50298c6031de7b71ffffe054142030fffdd1080a00507ffdf18808005238708a2e80504c49500017d7e031ffeff1fff800310809f00012698a1000102d8e18102d8e182031ffffd4698a0054100014698e14698e2030fffdd1080a0050ce6fd1ce79e0501ccaf06b3ce074cb300012bc3c13694ac0106e8f8dd06e8f8de034bc3bf4bc3c0030bc3c302a2949e011ffffd2bc3c2051f80814ac3c40504ad06e1a80714cf0001029fff02a0800304f8ff04f980031bc10180f4090bbd018cb20b11874cd80903f700011bc14cb6030bbd00014cb351bc014cb34cb40318fd0001029fff02a0800304e08104e0820318fd18fe031bc101e7c80102c79d02c79e0301ccaf01ccb0034cb301d0eb01029fff000103d2a1000103d2a103d2a203029fff05f2a2050493cd00013bcd9100013bcd913bcd92031ffffd5bcd900517ffff18808003029fff000103ba83ff03ba84800302d7bfff02d7c080031a9fff1aa080030493cd09b3d1054cb30780820718fd000103d2a1000103d2a103d2a203029fff000103d2a100014142030fffdd0fffde0304adbd00014100014142030fffdd1080a00504adbd04adbe0303d2a107ffe005029fff05f2a20504f8ff0aeba2071bc10180f4070bbd018cb20911870003f720be07059f41a00b).1
set_option maxHeartbeats 0 in
theorem good131 : sharpCheck [([6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61],6008)] 64 [4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] 4832 packed131 = true := by decide +kernel

def packed132 : SharpCert := (decodeCert 64 28388 0x105909f0590a00315a9ff00010ad4ff0001058fa10001058fa1058fa2037d000121e0df21f99301058fa10001198dfd000101ecf2a101ecf2a203198dfd198dfe0321e0df000101ecf2a101ecf2a2033aeedd3aeede03058fa13ffe80077d26f1800715a9ff000126f08126f082037d0001198dfd0dd0d101198dfd198dfe0326f08100010190afb7000103cf92c904dfc28205198dfd000169e09d69e09e0304f5dfdf04f5dfe00304f8cfff04f8d0800326f08152e090057d3ffefe0715a9ff15aafe050ad4ff258fa0090edc97000101ecf2a101ecf2a2033ffefd3ffefe031ffeff000170efa5000101b6c69f01b6c6a00370efa570efa6034b9a99289ed60102ccf09f0488f9e0070edc972edb980501a487000121e0df16e4c4011aba9f000169e09d69e09e0304f5dfdf04f5dfe00304f8cfff04f8d080033c9aff4fe28e030ad4ff000102a0bfdf02a0bfe00334efff000102a0bfdf000169dfff69e0800302d5a09d000169dfff10d5c99d0169dfff69e0800302d5a09d03bf809e0502a0bfdf04f5dffe0534efff02d5afe0055bbfb701969dec0102d5a09d02d5a09e0302d5afdf02d5afe0035bbfb75bbfb80360fbc70197c2b001368ac5000102a0bfdf02c5fe970103bf809d000105a885c5c705a885c5c80302acfb938f02acfb9390031fc0a7a91fc0a7aa0303bf809d1bf98d970302a0bfdf05dfbffe050190afb7000122ffa7c722ffa7c80303b0ef9703b0ef980360fbc716f0baaf010491eadf0491eae003368ac504c7f5a6094b9a99000105938fbf05938fc00302ccf09f05bfc0800d41519ba50104f5dffd04f5dffe0334efff34f080035bbfb70196d8b7015bbfb75bbfb80360fbc70001368ac5000105dfbffd05dfbffe030190afb7000160fbc701dbe08401368ac502a7b5c6074b9a99000102ccf0e1058ad0c20b0fffdd56f0a00b0ea1fb3ea19c0b).1
set_option maxHeartbeats 0 in
theorem good132 : sharpCheck [] 64 [28387, 8191, 1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] 28388 packed132 = true := by decide +kernel

def packed133 : SharpCert := (decodeCert 64 824 0x103c703c80314ff000103c703c80314ff158003059f000103c70001309130920307f5000134bf34c00307f507f60303c70ee10514ff000107f507f60303c70001018ea1018ea20334bf34c00307f50001078f07900334bf01d09301078f01bea00134bf3bd00507f53cb60503c70cf90514ff18c805059f1de80714ed000114ff0001039ca1000106aaaf000101c09d07eace0517ffff000114ecb9000106aaaf000101c09d000115a88315a8840303a8f5139dd70103a8f503a8f60314ecb9000115a883000111c7fd11c7fe0315a88315a884031895af2dbdb40506aaaf000103a8f5000103a8f503a8f6031b96e91ebfe00501c09d1ffffe0917ffff34d7880903e3df0001028ed6e7028ed6e8032097df0001059aa6f90001059aa6f9059aa6fa0302aeeec707c995c20511c7fd04f7afdf0118d0f9000102dfdfffff0001708b83ff000105909fffff0680ab84800502dfdfffff02dfe080800302d5bfefff000102d5bfefff02d5bff0800304ede988ff0aa388f980073c9aaff73c9aaff80338bae702e2ee8109039ca11f8082073ffd03dca00514ff158003059f000103d0e103d0e2030bbd000101a48701a4880306c7ff06c8800301b7df01b7e00303e3df45c20106c7ff000101a487000101a48701a4880306c7ff07ec880501b7df000101a487000101a48701a4880306c7ff00010edc97000101a487000141000101e1f701e1f8034142030edbd500014142030edbd50edbd60301a4871080a00706c7ff16c8a00701b7df09a3e80703e3df0be3c00703dc9f07c080051a9f25de0514ed2f8e0705b10001019de3000101b8e3000101a48701a4880306c6fb000101b8e307ffe00506a29b00019de308f8e40734bf01d2a405058739c80b).1
set_option maxHeartbeats 0 in
theorem good133 : sharpCheck [([28387, 8191, 1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61],28388)] 64 [823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] 824 packed133 = true := by decide +kernel

def packed134 : SharpCert := (decodeCert 64 824 0x117e117e2033ffd3ffe0311870001028089000105f3ff000101a48701a488034de7000105f3ff06c1e80501bdf7000101a48701a488034de7000105f3ff000101a487000101a48701a488034de7000105f3ff07e5f00701bdf707ffe00706e89f0e9a980717e1000102d2cf000104dfa7000101f1ef000102d2cf000104dfa709a3e80704e895000117ffff00010dba97000112c5e5000126f08126f0820312c5e512c5e6030dba971ffffe0517ffff25ba980504e8951ce896050297eb0eb1fa093ffd02d7ea0711873fc90303f700010294a900014142030fffdd0fffde0304adbd00014142030fffdd0fffde0304adbd04adbe030294a906c1e80501bdf700014100014142030fffdd1080a00504adbd00014100014142030fffdd1080a00504adbd04adbe030294a900010dba970dba980310809f00010dba97000112c5e500010dba971ffffe054100010dba97000115a883000115a88315a8840312c5e5000112c5e512c5e6030dba9735a88207410dbada050fffdd1dbab80704adbd00017d7e031ffeff1fff800310809f000126f081000126c7f726c7f80301998fdf000101998fdf01998fe00326f08101bfffe2051ffffd46f0800541000146efff000129d1f9df29d1f9e0031dd9b4a71dd9b4a80326c7f701bacbd3de0123fc93ff03fab492cf0126d4c78900010793b0db890793b0db8a036acfa59501b5a080a00701dfffdf05aa99e4054146f0c2050fffdd1080a00504adbd14adde050294a916c2880701bdf707ffe00706e89f0abac20717e10199e90103d2a100010dba97000112c5e500010dba971ffffe0514addd03db8f0126f081000172b097000126dfc726dfc80372b09772b0980326f0810199a09a051ffffd46f0800514addd14adde0303d2a125ba98070780810eef89053ffd01b9e4051187000107d18707d1880303f72c900524c739c807).1
set_option maxHeartbeats 0 in
theorem good134 : sharpCheck [] 64 [823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] 824 packed134 = true := by decide +kernel

def packed135 : SharpCert := (decodeCert 64 48 0x117000111120302ed02ee0301d701d80317180317000111120302ed02ee0301d701d803170001018f00014700010385038603474803018f01d80501ef0001110001470001474803115a057d0001038503860347000103850de10103f7000111870001118711880303f715800521c125ba05038503e0034703ce051100010385000121c121c203038503860347000111870001118711880303f700011187000118fd000126ff3ffe05118711880303f715800521c136c2070385004712a4051103e0077d01d80701ef03800701d702c30105b110d901059f05a0031a9f1aa00305870047000126ff2780031187000114cf000114cf14d00326ff3bd005118711880303f7000126ff278003118700014cb34cb40318fd000118fd18fe0326ff3ffe05118711880303f7158005059f001a9f000103d2a103d2a20306b3cd000117ffff000176d4ff01a7e4d50377c09f77c0a0030193c597000101ade3d701ade3d80377c09f000101ade3d705ee86d301028ca0a700010bdada9f0bdadaa00301ade3d703ba84800577c09f02a5a3f8050193c597028b85b80564bac702b3e2850506b3cd1eb3ce0501c0f107f4c00505cf3a900b04d70fda091704f009175405376807).1
set_option maxHeartbeats 0 in
theorem good135 : sharpCheck [([4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61],4832), ([823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61],824), ([823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61],824)] 64 [47, 43, 23, 19, 13, 11, 7, 5, 31, 61] 48 packed135 = true := by decide +kernel

def packed136 : SharpCert := (decodeCert 64 24 0x1030001050001030a050d00010900010500010300010d00010500010318070d00010922093700011700011718033750050300012700012728030d0001090001230001270001410001276a050d00010964090d00010d0e030900012700012728030d00010900011d00012300012700010f10036d00014100012701d8070d00010d0e030901820b0d00010d0e0309580b37000301940f050001350001050001030001470001350001050001030188091700013500010500010300010f10036700014700013500010500010301f00b1758091d00014700013500010500010300010f00010f10033700012f0001470001350d010518010302800f1700010f1003670001470001350001050001019b019c0301eb01ec030300010f000173000101e9000102dd02de030f02ee07670001595a0302ed02ee036768034700015911b901595a0302ed03c80501af01b0033501c101028d028e0302930294030399039a0305000102ab07a501058705880302ab02ac03019b000139c739c80359000108ff0980033aa13aa20301d100019b03c80701eb05b4070302800d1702880d1d01be0d19000101cb01cc0301ef01f00317001d000101cb000111000102994d011102ac0501a102a00111120301a101a20301cb039b0701ef003503f207195007030005019a110d6c0f).1
set_option maxHeartbeats 0 in
theorem good136 : sharpCheck [([43, 37, 23, 19, 13, 11, 7, 5, 31, 61],44), ([127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],128), ([103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61],104), ([523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61],524), ([47, 43, 23, 19, 13, 11, 7, 5, 31, 61],48)] 64 [23, 19, 13, 11, 7, 5, 31, 61] 24 packed136 = true := by decide +kernel

def packed137 : SharpCert := (decodeCert 64 20 0x11f00011700010d00010900010d00010918053750070300010d00010900010d00010918051f00011700010d00010900012700011740050d000109180537500703540b0500011700011718031d00011700010304031718031d36050100011d1e030102031700010304031700010328031718031d00010300013b00010340051700010300013b0001034005171c051d3a071950070300013f40031700013f40031718031d00013f00013f40031700013f00013f40031758051d76070100011718031d00011700011718031d36050120051700013f00014100013f0182051700014100013f00016500011700014100013f02800917019a071d00014100013f00014700011d00011700014100013f02800b1700016500011700014100013f00010185000135000101b30f016500011701a50141440104af04b0033f04f00f1702980b1d01b8091901900903540b055a0d0d0003540d).1
set_option maxHeartbeats 0 in
theorem good137 : sharpCheck [([23, 19, 13, 11, 7, 5, 31, 61],24)] 64 [19, 13, 11, 7, 5, 31, 61] 20 packed137 = true := by decide +kernel

def packed138 : SharpCert := (decodeCert 64 12 0x10304030100010b00010b0c030500010300010304030100010b0001051809030001030001170001031c05010001030403010203030001170001030001170001191a03031c050100010300010304030106050322090d0001030001030403010001030001090a031900010300010900012b0001093605190001191a030328070100011d1e030102030324090d1809031c0b010001050001170001050001050603171e05051e051118050102030300010b00010b00010300010b00010b00010b0c03031c070d00010300010304030d12050500011700011718031300010b00011700011f38050300011700011700011718031730051300010b00011718031718031f2003033c090d19010d0e0305500d03000100010b0c031700011718030b00011718031718030b0c03172405170001170001171803230001170001171803233c051700011718031700011728017700011baf1bb0030299029a03028d028e0377780317019005173005230001170001039100014d000104a1000107c50fc80917019b03170017001701ea052354071754070500116c0b013207033a1101200f).1
set_option maxHeartbeats 0 in
theorem good138 : sharpCheck [([37, 19, 17, 13, 11, 7, 5, 31, 61],38), ([127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61],128), ([151, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61],152), ([19, 13, 11, 7, 5, 31, 61],20)] 64 [11, 7, 5, 31, 61] 12 packed138 = true := by decide +kernel

def packed139 : SharpCert := (decodeCert 64 3 0x1030001050001030001050001030a05010001050001030001050001050603030a05010c07031009010001030403010001050001030001030403010001050c07030001050603030001050001030a050d0001030001050001030a050d1205031205010001030001050001030a050d00010312050106050300011100010500011100010518050300010500010900011100010500011718030922070d0001170001090001170001191a030922050d30070322090100011100010500010300010900010500010506031300010506031314030924070d00011d00011d1e030500011d00011718031d1e030524051d24050d2c05031c07011e0903220b010003100b010e09020907).1
set_option maxHeartbeats 0 in
theorem good139 : sharpCheck [([11, 7, 5, 31, 61],12)] 64 [31, 61] 3 packed139 = true := by decide +kernel

theorem excluded0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [541, 271, 43, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 542 → False := by
  apply sharpSound C _ _ _ _ _ _ good0
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 33554168 → False := by
  apply sharpSound C _ _ _ _ _ _ good1
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4431871, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 4431872 → False := by
  apply sharpSound C _ _ _ _ _ _ good2
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good3
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded1 C
  · exact excluded2 C
theorem excluded4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good4
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded3 C
theorem excluded5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [69247, 18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 69248 → False := by
  apply sharpSound C _ _ _ _ _ _ good5
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 542 → False := by
  apply sharpSound C _ _ _ _ _ _ good6
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded5 C
theorem excluded7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 38 → False := by
  apply sharpSound C _ _ _ _ _ _ good7
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded0 C
  · exact excluded4 C
  · exact excluded6 C
theorem excluded8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [34303, 16381, 13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] [3] 34304 → False := by
  apply sharpSound C _ _ _ _ _ _ good8
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good9
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded8 C
theorem excluded10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [151, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] [3] 152 → False := by
  apply sharpSound C _ _ _ _ _ _ good10
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [191, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 192 → False := by
  apply sharpSound C _ _ _ _ _ _ good11
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 367, 257, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good12
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 2096894 → False := by
  apply sharpSound C _ _ _ _ _ _ good13
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 9344 → False := by
  apply sharpSound C _ _ _ _ _ _ good14
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded13 C
theorem excluded15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good15
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good16
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded14 C
  · exact excluded15 C
theorem excluded17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 16382 → False := by
  apply sharpSound C _ _ _ _ _ _ good17
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 12242 → False := by
  apply sharpSound C _ _ _ _ _ _ good18
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded17 C
theorem excluded19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 6122 → False := by
  apply sharpSound C _ _ _ _ _ _ good19
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded18 C
theorem excluded20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 12554 → False := by
  apply sharpSound C _ _ _ _ _ _ good20
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good21
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded20 C
theorem excluded22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good22
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4194272 → False := by
  apply sharpSound C _ _ _ _ _ _ good23
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good24
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded23 C
theorem excluded25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1532 → False := by
  apply sharpSound C _ _ _ _ _ _ good25
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded19 C
  · exact excluded21 C
  · exact excluded22 C
  · exact excluded24 C
theorem excluded26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 74 → False := by
  apply sharpSound C _ _ _ _ _ _ good26
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded11 C
  · exact excluded12 C
  · exact excluded16 C
  · exact excluded25 C
theorem excluded27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [3181, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 3182 → False := by
  apply sharpSound C _ _ _ _ _ _ good27
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 108632 → False := by
  apply sharpSound C _ _ _ _ _ _ good28
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good29
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 121952 → False := by
  apply sharpSound C _ _ _ _ _ _ good30
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded29 C
theorem excluded31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [132071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 132072 → False := by
  apply sharpSound C _ _ _ _ _ _ good31
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 195072 → False := by
  apply sharpSound C _ _ _ _ _ _ good32
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good33
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good34
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048448 → False := by
  apply sharpSound C _ _ _ _ _ _ good35
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 372872 → False := by
  apply sharpSound C _ _ _ _ _ _ good36
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded35 C
theorem excluded37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good37
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good38
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good39
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded38 C
theorem excluded40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 210944 → False := by
  apply sharpSound C _ _ _ _ _ _ good40
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded34 C
  · exact excluded36 C
  · exact excluded37 C
  · exact excluded39 C
theorem excluded41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good41
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 372872 → False := by
  apply sharpSound C _ _ _ _ _ _ good42
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded41 C
theorem excluded43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 407222 → False := by
  apply sharpSound C _ _ _ _ _ _ good43
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good44
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good45
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded44 C
theorem excluded46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good46
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded42 C
  · exact excluded43 C
  · exact excluded45 C
theorem excluded47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 372872 → False := by
  apply sharpSound C _ _ _ _ _ _ good47
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good48
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded31 C
  · exact excluded32 C
  · exact excluded33 C
  · exact excluded40 C
  · exact excluded46 C
  · exact excluded47 C
theorem excluded49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good49
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good50
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded28 C
  · exact excluded30 C
  · exact excluded48 C
  · exact excluded49 C
theorem excluded51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37591, 11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 37592 → False := by
  apply sharpSound C _ _ _ _ _ _ good51
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 5504 → False := by
  apply sharpSound C _ _ _ _ _ _ good52
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded50 C
  · exact excluded51 C
theorem excluded53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048448 → False := by
  apply sharpSound C _ _ _ _ _ _ good53
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good54
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1572608 → False := by
  apply sharpSound C _ _ _ _ _ _ good55
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good56
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded53 C
  · exact excluded54 C
  · exact excluded55 C
theorem excluded57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good57
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded56 C
theorem excluded58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 210944 → False := by
  apply sharpSound C _ _ _ _ _ _ good58
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good59
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded57 C
  · exact excluded58 C
theorem excluded60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [24571, 9397, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 24572 → False := by
  apply sharpSound C _ _ _ _ _ _ good60
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 6144 → False := by
  apply sharpSound C _ _ _ _ _ _ good61
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded59 C
  · exact excluded60 C
theorem excluded62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 56822 → False := by
  apply sharpSound C _ _ _ _ _ _ good62
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good63
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good64
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded62 C
  · exact excluded63 C
theorem excluded65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [15241, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 15242 → False := by
  apply sharpSound C _ _ _ _ _ _ good65
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good66
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 243872 → False := by
  apply sharpSound C _ _ _ _ _ _ good67
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 16382 → False := by
  apply sharpSound C _ _ _ _ _ _ good68
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded66 C
  · exact excluded67 C
theorem excluded69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good69
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good70
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8808 → False := by
  apply sharpSound C _ _ _ _ _ _ good71
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded69 C
  · exact excluded70 C
theorem excluded72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good72
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 11744 → False := by
  apply sharpSound C _ _ _ _ _ _ good73
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded72 C
theorem excluded74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good74
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 13184 → False := by
  apply sharpSound C _ _ _ _ _ _ good75
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded74 C
theorem excluded76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good76
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [150343, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 150344 → False := by
  apply sharpSound C _ _ _ _ _ _ good77
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 18794 → False := by
  apply sharpSound C _ _ _ _ _ _ good78
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded76 C
  · exact excluded77 C
theorem excluded79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good79
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good80
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good81
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded80 C
theorem excluded82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 13184 → False := by
  apply sharpSound C _ _ _ _ _ _ good82
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded81 C
theorem excluded83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good83
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good84
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded83 C
theorem excluded85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 37592 → False := by
  apply sharpSound C _ _ _ _ _ _ good85
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded84 C
theorem excluded86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 11744 → False := by
  apply sharpSound C _ _ _ _ _ _ good86
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded82 C
  · exact excluded85 C
theorem excluded87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good87
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good88
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded71 C
  · exact excluded73 C
  · exact excluded75 C
  · exact excluded78 C
  · exact excluded79 C
  · exact excluded86 C
  · exact excluded87 C
theorem excluded89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 368 → False := by
  apply sharpSound C _ _ _ _ _ _ good89
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded27 C
  · exact excluded52 C
  · exact excluded61 C
  · exact excluded64 C
  · exact excluded65 C
  · exact excluded68 C
  · exact excluded88 C
theorem excluded90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good90
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 9398 → False := by
  apply sharpSound C _ _ _ _ _ _ good91
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded90 C
theorem excluded92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4811581, 2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4811582 → False := by
  apply sharpSound C _ _ _ _ _ _ good92
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good93
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded92 C
theorem excluded94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 75182 → False := by
  apply sharpSound C _ _ _ _ _ _ good94
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded93 C
theorem excluded95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good95
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good96
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded95 C
theorem excluded97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 52322 → False := by
  apply sharpSound C _ _ _ _ _ _ good97
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded96 C
theorem excluded98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [98047, 94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 98048 → False := by
  apply sharpSound C _ _ _ _ _ _ good98
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good99
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded91 C
  · exact excluded94 C
  · exact excluded97 C
  · exact excluded98 C
theorem excluded100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [13183, 9397, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 13184 → False := by
  apply sharpSound C _ _ _ _ _ _ good100
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 18794 → False := by
  apply sharpSound C _ _ _ _ _ _ good101
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 15824 → False := by
  apply sharpSound C _ _ _ _ _ _ good102
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good103
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded101 C
  · exact excluded102 C
theorem excluded104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 384 → False := by
  apply sharpSound C _ _ _ _ _ _ good104
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded99 C
  · exact excluded100 C
  · exact excluded103 C
theorem excluded105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4194272 → False := by
  apply sharpSound C _ _ _ _ _ _ good105
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good106
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded105 C
theorem excluded107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good107
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded106 C
theorem excluded108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [3181, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 3182 → False := by
  apply sharpSound C _ _ _ _ _ _ good108
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 37592 → False := by
  apply sharpSound C _ _ _ _ _ _ good109
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1524 → False := by
  apply sharpSound C _ _ _ _ _ _ good110
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 824 → False := by
  apply sharpSound C _ _ _ _ _ _ good111
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded109 C
  · exact excluded110 C
theorem excluded112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good112
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded89 C
  · exact excluded104 C
  · exact excluded107 C
  · exact excluded108 C
  · exact excluded111 C
theorem excluded113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 44 → False := by
  apply sharpSound C _ _ _ _ _ _ good113
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded26 C
  · exact excluded112 C
theorem excluded114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good114
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 18541, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good115
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good116
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 9152 → False := by
  apply sharpSound C _ _ _ _ _ _ good117
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded114 C
  · exact excluded115 C
  · exact excluded116 C
theorem excluded118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1472 → False := by
  apply sharpSound C _ _ _ _ _ _ good118
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded117 C
theorem excluded119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 3301, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good119
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 2162 → False := by
  apply sharpSound C _ _ _ _ _ _ good120
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded119 C
theorem excluded121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good121
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded118 C
  · exact excluded120 C
theorem excluded122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good122
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1628 → False := by
  apply sharpSound C _ _ _ _ _ _ good123
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded122 C
theorem excluded124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 104 → False := by
  apply sharpSound C _ _ _ _ _ _ good124
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded123 C
theorem excluded125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4194271, 131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4194272 → False := by
  apply sharpSound C _ _ _ _ _ _ good125
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good126
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 26162 → False := by
  apply sharpSound C _ _ _ _ _ _ good127
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524 → False := by
  apply sharpSound C _ _ _ _ _ _ good128
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded125 C
  · exact excluded126 C
  · exact excluded127 C
theorem excluded129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good129
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 6008 → False := by
  apply sharpSound C _ _ _ _ _ _ good130
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded129 C
theorem excluded131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4832 → False := by
  apply sharpSound C _ _ _ _ _ _ good131
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded130 C
theorem excluded132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [28387, 8191, 1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 28388 → False := by
  apply sharpSound C _ _ _ _ _ _ good132
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 824 → False := by
  apply sharpSound C _ _ _ _ _ _ good133
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded132 C
theorem excluded134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 824 → False := by
  apply sharpSound C _ _ _ _ _ _ good134
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 48 → False := by
  apply sharpSound C _ _ _ _ _ _ good135
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded131 C
  · exact excluded133 C
  · exact excluded134 C
theorem excluded136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [23, 19, 13, 11, 7, 5, 31, 61] [3] 24 → False := by
  apply sharpSound C _ _ _ _ _ _ good136
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded113 C
  · exact excluded121 C
  · exact excluded124 C
  · exact excluded128 C
  · exact excluded135 C
theorem excluded137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [19, 13, 11, 7, 5, 31, 61] [3] 20 → False := by
  apply sharpSound C _ _ _ _ _ _ good137
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded136 C
theorem excluded138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [11, 7, 5, 31, 61] [3] 12 → False := by
  apply sharpSound C _ _ _ _ _ _ good138
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded7 C
  · exact excluded9 C
  · exact excluded10 C
  · exact excluded137 C
theorem excluded139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [31, 61] [3] 3 → False := by
  apply sharpSound C _ _ _ _ _ _ good139
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded138 C
theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hm : 256 ≤ padicValNat 2 n) (ht : 512 ∣ padicValNat 2 n ∨ padicValNat 2 n % 2 = 1) : False := by
  obtain ⟨P,C,start⟩ := initial_cases hn hc he hm ht
  exact excluded139 C start
end Case0
end FiveHigh

namespace FiveFixed
def readVar : ℕ → ℕ → ℕ × ℕ
  | 0, buf => (0,buf)
  | fuel+1, buf =>
    let byte := buf % 256
    let rest := buf / 256
    if byte < 128 then (byte,rest) else
      let next := readVar fuel rest
      (byte-128+128*next.1,next.2)

def decodeCert : ℕ → ℕ → ℕ → SharpCert × ℕ
  | 0, _, buf => (.cut,buf)
  | fuel+1, N, buf =>
    let tag := readVar 24 buf
    if tag.1 = 0 then (.cut,tag.2) else
      let dist := readVar 24 tag.2
      let L := N + dist.1
      let count := (tag.1-1)/2
      let window := if tag.1 % 2 = 1 then 16*L else 0
      let init : List (ℕ × SharpCert) × ℕ × ℕ := ([],N-1,dist.2)
      let result := (List.range count).foldl (fun st _ =>
        let delta := readVar 24 st.2.2
        let p := st.2.1+delta.1+1
        let child := decodeCert fuel (p+1) delta.2
        ((p,child.1)::st.1,p,child.2)) init
      (.node L window result.1.reverse,result.2.2)

namespace Case5
def packed0 : SharpCert := (decodeCert 64 3 0x1050001050603030001050001050603030001050001050603030a05010001110001010001111405050001110001051805030001050001030001110001050001171803031c07130001170001030001170001170001171803375005031c05133007050001131403030001210001232403130001230001171803232403133805033a0713000123000117180323240317000117000117180323000117000102ed02ee0301ef01f003171803233c05175407135007051e0703280b011e09031009040f07).1
set_option maxHeartbeats 0 in
theorem good0 : sharpCheck (anchor := 5) [] 64 [5, 31, 61] 3 packed0 = true := by decide +kernel

theorem excluded0 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 5) P m) : St P [5, 31, 61] [3] 3 → False := by
  apply sharpSound C _ _ _ _ _ _ good0
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hm : 256 ≤ padicValNat 2 n) (ht : padicValNat 2 n % 4 = 2) : False := by
  obtain ⟨P,C,start⟩ := initial1 hn hc he hm ht
  exact excluded0 C start
end Case5
end FiveFixed

namespace FiveFixed
namespace Case17
def packed0 : SharpCert := (decodeCert 64 1214 0x103dfff03e080030199df0001088597000103dfff03e080030199df00010199df0199e003088597099ef80503fa81000103dfff03e080030d98f90d98fa0309bea500010d98f949bd90011ffffd1ffffe030d98f90d98fa0309bea516d7a00501a8df00012398bf000103dfff000106f8c15cf5f20106f8c1609a85031c9ffd000101b2decd01b2dece0326d0c726d0c8030199af9901baf6c8031c9ffd01a5c3de0303dfff26f8c0070199df00015da09f01d1f582015da09f5da0a00301bfffe1029da082051ffffd52d6ba030199df0199e003088597000109e28d17da8d0103dfff01ccb0e00101dfffdf01dfffe0030199df000101e199bf01e199c00308859716e1860903fa8102b7aee50101dc9fdf01dc9fe00303dfff000101e69df7059f8bff0101c080c7000101e69df703a69ec00505b19f000103a69ebf03a69ec00305b19f05b1a00302d4b09f000107e087ff000101f08287000107e087ff000101f0828709d08a880507fffe97000107e087ff000111effffd11effffe0301f08287000133b6dbbf000133b6dbbf33b6dbc0031aaff7ff15d7d89a0107e087ff00017bf5e99bcd00012deff490b101d7c0ed94c5012dde8fffff01d7c3edac800701f0828757b6ddc80907fffe9711d088a00703a69ebf000118bfeaf5000118bfeaf518bfeaf6032187d2c1000118bfeaf5000118bfeaf518bfeaf6032187d2c139c7bdb80562b8a7df000101a8c085dd0001059fffffff05a08080800301a8c085dd01a8c085de032187d2c1000102c08095ff02c08096800302dfffe9ff5cb0c5db01059fffffff05a08080800301c9c7d89f06e1caeda30562b8a7df02ac808080072fa69edf01cba683f80905b19f000162e2abbf62e2abc00302d4b09f17d088a00d01dfffdf069fff98090d98f910f8fa050ae7853ef8c00d26b70182b1fa013b98ef3b98f00302b3c502b3c6031dccb71dccb803099ef701d1c4aa01108aa9108aaa030dc28d38e3a101099ef7218bc5050f87bf18a6b80507d0891ff6c20f).1
set_option maxHeartbeats 0 in
theorem good0 : sharpCheck (anchor := 17) [] 64 [1213, 607, 367, 127, 23, 19, 13, 11, 7, 5, 17, 31, 61] 1214 packed0 = true := by decide +kernel

def packed1 : SharpCert := (decodeCert 64 24 0x101cb01cc0301d7000101cb000104ef000107a10c920501a11f83010bbd0bbe031a9f1aa0030287000138cf38d00307ad07ae031a9f0001048f50910107ad04c5d8011ffffd1ffffe031f80811f8082033ffd4fd0031a9f25de0702871ca8051df920820501a101a20301cb02ee0501d703a40517000101bf000106df000101bf000104ef000101bf06b0050281000104ef000101bf000104ef000101bf06b005028108b20704dd08a00723000106df088e01028111a101189700013ffd3ffe031ca722e801189734c00502811a9a0504dd06e0052307840501cb000107f5000104ef00010d8f0d900307a1000125ef000129000125ef25f003292a0307f5029c0104ef000125ef0001078081078082033ffd3ffe0325ef25f0030d8f33800507a13aa20b7d000107bf07c00326990001249d249e031bdf1be0032699269a0307f50001249d000117e117e203249d249e031bdf3ffe052e8f2e900304ef00013bff3c80031bdf00010487af00010487af0487b00302e0ef06e8a00517e100010487af00010487af0487b00302e0ef000168dff700011fd5c711fdc2011bbbc3000104e8f6c1000119d281831ebaf7c6052ae79b01ced8a00917e107808207249d00010a8adf000105f4fd00010a8adf0fffde0507ffdf128ac00507a49f07a4a0031bdf01bd870732ff4ee00503c10004dd3ba00b230001249d249e0314b114b20307ad07ae031ca71ca8031f9b22da0301cb16f60d01ef0c800b1700010293000105870001029300010ecf0ed0030587079c0501d700010281000126cf000126ff0190010dd10496f20118fd00010798ff0799800326ff4dd00734bf01829007028102ad030385000139c739c80301d706e00701ef00010b9f0ba0031bdf1be00325ef000118fd18fe030b9f000118fd00010780810780820318fd18fe030b9f249e051bdf27800525ef31b603179f3d900502870cec0b4f02d809).1
set_option maxHeartbeats 0 in
theorem good1 : sharpCheck (anchor := 17) [([1213, 607, 367, 127, 23, 19, 13, 11, 7, 5, 17, 31, 61],1214)] 64 [23, 19, 13, 11, 7, 5, 17, 31, 61] 24 packed1 = true := by decide +kernel

def packed2 : SharpCert := (decodeCert 64 9134 0x108cf000103bcc7000103bcc703bcc80308cf03c5980503a9f900014100014142030fffdd1080a00507ffdf000107ad8107ad82037d000138d0fd38d0fe0307ad816ce3e40110ef8110ef820338d0fd00016f92df6f92e00310ef81000121da9d000102998df902998dfa0321da9d21da9e036f92df0190ecfe0510ef8114e8cc0338d0fd49c0800507ad813ffe80057d07ae80051ffeff1ffffe0510809f00016f92df6f92e00349bfff49c0800327acff000101a9f0eb01babb95010199c3b3000103bccbdf0001048080c29f039aa1dbad010395c3aaff0795c3eda0055abc94e75fc8aadf0307fffe9707fffe980303bccbdf06d0f6dd030199c3b304d68f940501a9f0eb02c3b4a0056f92df000104d68f934192ac9d01068080a087068080a0880301dfffe3f702a9ee88da031cd68bb325ddcfa603029983cb06ef92e00570ecff0389f0cc0741000101a9f0eb04bdd0b5010199c3b30199c3b40301a9f0eb0287dcba036f92df08beddc1c301068080a087068080a0880301dfffe3f702c7b5b8ab031cd68bb31fedefaf03029983cb029983cc0370edc10389f18e070fffdd37ada00707ffdf1880800503c597000104bef99704bef9980303a9f90eeef20710ef000107ad8107ad820309c4bd000109c4bd09c4be0316bbbf1ffffe0508a7ef00010a84a9000117fce122818c050fb09d00010a84a9000107ad8102a0a4890101bdc0f501bdc0f6036c8fcd6c8fce030a84a9000102a0afff02a0b080030bc4e8870bc4e8880301bfe6891efd96bf0102a0afff188da9970137adaeff37adaf80030d84ce9129e7dce30501bdc0f502fda780057693f77693f80307ad8111b1ac0510cfdf01dfdc88010a84a9000107ffd09f07ffd0a00303c597e7000102a0afff0af5deda0102a0afff02a0b0800307ffd09f000119ce87ff000119ce87ff19ce8880031d909cff2989f8ffc00101aba0f3ff0385f5e7e3030aa0809f40fea5a00703c597e70de598880703f3baf707b8d2e00507ad81000102a0afff000102a0afff02a0b080030fbfd08111e080820510cfdf22818c070fb09d31b1aa0908a7ef22e4c0050a899f768b820112b18f2efdd00304beef00010ff6bfff0ff6c080030890812fbd960938cf03fc8a09).1
set_option maxHeartbeats 0 in
theorem good2 : sharpCheck (anchor := 17) [] 64 [9133, 8191, 4567, 571, 191, 127, 73, 37, 19, 13, 11, 7, 5, 17, 31, 61] 9134 packed2 = true := by decide +kernel

def packed3 : SharpCert := (decodeCert 64 74 0x12f00014700013b070103000101bd000101bb000101bb01bc034700012f0001069306940347000107f5000104ef000113e913ea0308c3000108ff0980031ca7000101d1000147ed2c880101d149c00507ad000110ef000110ef10f00336fd00010fb09d0fb09e0308a7ef08a7f0030fd88f25adfa0107808116d8920536fd36fe0301d10007ad50ee091ca725a8071f9b3bc40502fb18a6093f04fa0d170001109510960317f317f4030bf90bfa0305c305c40303b703b8037705c30101e3000139c739c80304af06940547000108ff00010dd10dd20318fd00011dff00010dd100010dd10dd20318fd0001038da1038da20318fd18fe031dff44d00708ff3ffe071f9500010798ff079980031dff1e800308ff0001018fff000101e7df000103dfff0eacc30103dfff03e08003018fff06d7e0070780810890820518fd00014142030fffdd0fffde0306efdf03dfdb0110809f05fef5a6011ffffd1ffffe03410af5e7010fffdd1080a00506efdf16f08005018fff0befd4017d7e031ffeff1fff800310809f000101ebbfff01ebc0800301dcf29f00010cfadbbd0cfadbbe0301dcf29f01dcf2a00306d7cdff00010ddffbff0ddffc800301ebbfff00010ddffbff17a6d6dd0101ebbfff0fcbbc800501dcf29f000102d0e0c100011a9fffff05d1ee8bec011a9fffff1aa0808003068080a087069aa0a088051586848f00011a9fffff1c9ec8afc4011a9fffff1aa0808003069586a49706afa6a4980501caf9dfe706b1a3a58b0502d0e0c102d0e0c2030cfadbbd4ae1d7c50101dcf29f11a8aea00706d7cdff0aa080a00707dfffdf1094c0800741000101ebbfff01ebc0800301dcf29f00010cfadbbd0cfadbbe0301dcf29f01dcf2a0030eb7cea11094c0c2050fffdd1080a00507ffdf188080050798ff0f98e00726ff3ffe051f952896051fa947c007570298071d01ee0d).1
set_option maxHeartbeats 0 in
theorem good3 : sharpCheck (anchor := 17) [([9133, 8191, 4567, 571, 191, 127, 73, 37, 19, 13, 11, 7, 5, 17, 31, 61],9134)] 64 [73, 37, 19, 13, 11, 7, 5, 17, 31, 61] 74 packed3 = true := by decide +kernel

def packed4 : SharpCert := (decodeCert 64 38 0x13b00010300012f00014700013b00010301b8091700014700013b00010300013b00017700014701fb013b000109b509b60339c739c80302ab02ac0303870388030302bc0b1701a0091d0019000103bb000101f5000101f506f1fe0345c1000145c145c2030382f94c9a0103c8bb03c8bc03028683000112bd8f12bd900317ffff1880800305cebf05cec0030be7000117ffff000102b7ff000103dfff000108e7ff000102b7ff000110fffd10fffe030b9fff0ba0800303dfff0f80800717ffff1e98800703b4d14dd2f00108e7ff000102a5d6bb02a5d6bc030192eb9d0192eb9e036cd39f6cd3a00302b7ff000101a1a9fea30effdfa7c30109efffbfff09efffc0800301a1a9fea301a1a9fea4030293a988db000109efffbfff0182e08aace60103b4d386ff0da4d2c7800504c6e1cc8507fbb4d3860702a5d6bb02a5d6bc030192eb9d0192eb9e036f8b9f6f8ba00303dfff000103b4d2df03b4d2e00302c8ecff02c8ed80036fd4df000109f0809f00010eb7ffff000111effffd11effffe0309f0809f18a880a00506ed94bf10dd94e00572eb9f01e2c080051bb4d12ab4d20902a5d51ddaa80707d700011395ff000106f5d300010effff000106f5d300010effff15f5d40504e9ff0ccff30104e9ff04ea80031395ff2df5d40905e1ff1aa4c40544cf000103dfff000106f8c1000106f8c106f8c2031c9ffd07e5c90103dfff26f8c0071ea6cf2286d00501d8af0880f6114f048c0503000103bb000105a105a2033b00017778030af500017778030af50af60301830bfa05039d000105dd08fc054700013500010afd0afe034100010dcb0dcc0314ff00010dcb00012ad300010dcb38a00514ff22cc050cf7000114ff00013ffd3ffe0314ff1580030cf721f805059900010dcb000132b100011b97000104f2b104f2b20301c6e501c6e6032bd12bd2031b971b980332b14dca050dcb3ffe050ea5000115e5000106e4e906e4ea0337e337e40315e515e6030dcb000101b6b1000101b6b101b6b2031ccb000105c9cf05c9d00301d2fd01d2fe0315e5000107b2b307b2b4030dcb01f6b0090ea531d80718eb34de070bed00010dc78300010dc7830dc784031ffeff00010dc68500013e8f9b01b6b2d7014dc6814dc682030dc6854bd5a2057d00010bd7a10001449adf00010bd7a14ff2820532b7f906c1a7ad011b8e8700010bb1c0ff0bb1c18003078081e1078081e20332b7f94dc682050dc68500010eb5afff0eb5b08003018ff081018ff082037d4bd6a0091ffeff31afca0710809f000106e5b389000106e5b38906e5b38a0307cffcf50eb5b0800501bff09f02aaebee030fbfdf4d86840932ff3380030bbf3ec00b019306cc0d05019a0f).1
set_option maxHeartbeats 0 in
theorem good4 : sharpCheck (anchor := 17) [([73, 37, 19, 13, 11, 7, 5, 17, 31, 61],74)] 64 [37, 19, 13, 11, 7, 5, 17, 31, 61] 38 packed4 = true := by decide +kernel

def packed5 : SharpCert := (decodeCert 64 608 0x130df30e00326ff000117e1000102808900010684bf000103b28700010d8bbf00010684bf0001138fff1390800303b28716c2880701bdf7000102ccff02cd80030d8bbf00010684bf00010effff0f808003138fff1390800303b287000102ccff00010cb2ff000110fffd000110fffd10fffe030cb2ff1db2fe0502ccff0f8080050d8bbf00011ffffd1ffffe030d8bbf0d8bc0030684bf00014fa7ff03c9e0010effff0001448493448494033dd3cb07939b960105ffffff06808080030181d7df0181d7e0035ea7ff019bfbcc05138fff71b8800703b287198f880901bdf71880800906e89f11dce00917e10297ec0518fd000104e895000104e89504e8960302808900010effff00017d00013ea881000117a4c517a4c60301d5fd00013ea8813ffe80057d3ea9800510feff00010194e7a90194e7aa033ffdff3ffe80037d7e0310feff10ff80030effff1ffffe0710809f00014fa7ff0a92ba010effff00017dc2e300010280c4e30280c4e40318fac300013ea881000109c7b5f700012fff00012fff30800307fce7e8d707fce898d80502d7e7a90c9f9da2051ffffd01f4e5a8094100017dc2e3018daba00118fac300015ea8c101f4e5ea070fffdd6ea8a00906c1e70001028ba7af028ba7b00308a6972de8a00930df0799800726ff57e00714ff000103b28700010684bf7bb90103b28709b6c80501bdf700010684bf0001138fff1390800303b28700010d8bbf00010d8bbf0d8bc0030684bf000110fffd06a2b4f00110fffd36f7eb030effff1ffffe05138fff13c4c10303b28716c2880701bdf70af4c00706e89f0bd8a0076cdf6ce003269f62a007).1
set_option maxHeartbeats 0 in
theorem good5 : sharpCheck (anchor := 17) [] 64 [607, 103, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] 608 packed5 = true := by decide +kernel

def packed6 : SharpCert := (decodeCert 64 131072 0x10ad4ff0ad5800310809f00010ad4ff0ad580034100010ad4ff000127908927908a0315aafd00010ad4ff1ffffe05410ad5c2050fffdd1080a00503a0b700017d7e031ffeff1fff800310809f000127908900012790893d8ecb031ffffd47908805410001479087000125809f2580a00377c09f000125809f000125809f2580a00377c09f019cc0c005308fdf000177c09f77c0a003308fdf308fe00368dff72784b30177c09f00010588bfdf000117bbfff517bbfff60307bc81ff00014df081e74df081e8030d88bdf714c4bff80577c09f06808080050198efd70290aff80527908900010a8e81fd00010a8e81fd0a8e81fe030faffe8319be8082051ffffd02d7c0800b414790ca050fffdd1080a00503a0b713a0d805018d8500017d7e031ffeff1fff800310809f0001409fdf00014bd5a1000103faff000103faff03fb8003409fdf00014bd5a1018ff082071ffffd01abf58007410001409fdf00016bd59f000104afd49f000101b9ce95000104afd49f05e9a2b605308fdf000101b9ce95000104afd49f00015eb697855eb69786030dfffe970dfffe9803308fdf0699b2960703faff000109fe82870f9fd9dd010dfffe9717fe80a005348adf01baa1a803409fdf000106f4aabf06f4aac0036bd59f068fd4800b4101abf5c2070fffdd1080a00503a0b703c08f011ffeff0001308fdf5992cffe012fff06fed9affb89012fff308003048080929f05f0bbefe3d90103efffbfe707f0808288070dfffe970dfffe9803308fdf308fe003018ff08101bfffe2057d5eeab001308fdf13dad9c7e10107f080828707f0808288030dfffe970dfffe9803308fdf01adbaa4034ff28117a7eab6010681fbff22fff7990111fe809f17fffca005078081e111c7bfbb033ffefd01c080e0071ffeff52bf8d0513a0d7339fd805018d8514adde0703d2a118808009).1
set_option maxHeartbeats 0 in
theorem good6 : sharpCheck (anchor := 17) [] 64 [131071, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] 131072 packed6 = true := by decide +kernel

def packed7 : SharpCert := (decodeCert 64 752 0x1118711880303f70001118700013ffd3ffe03118711880303f71580051199000117e117e2033ffd3ffe031187000101c9c101c9c20336c7000104e3b104e3b20301cea501cea60336c736c80317e1000101c9c1000104dfa704dfa80304e3b104e3b20304e3000117ffff1880800304e3b104e3b20304e303f7830301c9c103dce80536c7000106b1d700010192d1bf0aaeff01028d998d000107bbefff07bbf0800307ffd09f07ffd0a00306f5b1c509b9fc8d036ace99048ab8e8071eb1d747a89f0336c706e8a00517e10297ec073ffd018ea807118711880303f7000104e3b1000101bdf700010fffdd0fffde0306c1e706c1e80301bdf701bdf80304e3b106a1aa0501cea506b1d80536c736c80317e1028ed50104e3b104e3b20301cea50385890336c703f9830101bdf701bdf80306e89f06e8a00317e14eaa053ffd57e005118701f68c0101cea501cea60336c7000106b1d700011ffffd1ffffe031eb1d71eb1d80336c706e8a00568e7019fb00503f71580051199269a070ce5000157df00014142030fffdd0fffde0303a0b700014142030fffdd0fffde0303a0b703a0b803018d8500014142030fffdd0fffde0303a0b7000141098acb014142030fffdd1080a00503a0b703d78b03018d8504adbe0503d2a10004e8950001279187000125809f2580a00301a7cfff000101a7cfff01a7d080034ff281000125809f0001038ce28d0ea4e00125809f03b1e2ae0501a7cfff000103b1e2ad4ad29ea70117bbfff517bbfff6030adcdbf7000106828481f906828481fa0301f19cda8501f19cda860309e7e3ff14c4bff80501a7cfff04d9b2ae054ff281029cc2a20718edf500010290aff70290aff80327918702b7c180091ffeff000118a1f8f7000119fd988700010290ffffff00010290ffffff02918080800305fad2a100010296fad2a10296fad2a2030192ed8bfd000102e8e186f902e8e186fa0306c3cfbcc106c3cfbcc20301acb0c3bd01acb0c3be0303a9e7de9f03a9e7dea00304bc9aa1df07e68280800902c2aef7000119fd9887000109f481ffff00010a8dff98870a8dff98880307efffffff029cb299fbc20107e8c4aef719e6c3c78009179bd1874bfd9180091ce89563f89e0702d7e90fbfe00b32ff018ae005078f298809).1
set_option maxHeartbeats 0 in
theorem good7 : sharpCheck (anchor := 17) [([131071, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61],131072)] 64 [751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] 752 packed7 = true := by decide +kernel

def packed8 : SharpCert := (decodeCert 64 44 0x12700012728031700011d000123000127000141000127018f05170182090d00010d0e03090001230001270001410001276a051700017d00011d0001230001270001018f000101e900017d230141000104f704f8032704e20b1702800b0d22010d0e03097c0b37000102ed02ee0304d704d80317000104a1000102ed00010ce5000104a1000102ed13f607018f00010ce5000103c100011199119a030ce5000114ff1580031dff1e800303c110a8055f000136c136c2035f600302ed00018f15860b03df0c800917000115bb000114ff1580030f8b000114ff01e1a9013ffd3ffe0314ff1580030f8b248c0515bb24c80547000126ff2780031187000126ff278003118711880303f7000118fd00015efb5efc0318fd27b90326ff3ffe05118700010780810780820318fd00010ec9f90ec9fa0307ffdf00010ec9f9000141420301b5e3000101b5e301b5e4030ec9f90fffde0507ffdf16c9da050798ff0f98e00526ff3ffe05118718860303f7158005258f3a9007018f0003f71b8c093768070301940d).1
set_option maxHeartbeats 0 in
theorem good8 : sharpCheck (anchor := 17) [([607, 103, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61],608), ([751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61],752)] 64 [43, 19, 13, 11, 7, 5, 17, 31, 61] 44 packed8 = true := by decide +kernel

def packed9 : SharpCert := (decodeCert 64 14 0x10b00011700011f38050300011718031718031300010b00011700011718031730051f20030324070d00013b3c030d0e03050001050001110001051805170001170001171803173005230001170001656603171803170001019b019c031d1e03176901353603019b019c031d0001028702880301d1000103c703b40103df000114ff15800303df03e00320e724c80559000114ff15800303df000114ff000126ff33870314ff15800303df18e00521c125a20502ed03c8053500010887000117b7000114ff00011cb91cba0318fd000118fd18fe0326ff3ffe0514ff15800317b72cb80508871fc005058700013bcf3bd00314ff00013ffd3ffe0314ff15800317b70001029fff02a0800304c3c704c3c80320e7000135c6ff61a3870365d3c765d3c80320e703bcd00368870188f0050d8f39c80703fd118e07019b059a071d01f0051736051730052354071356090300010304030d00010900011300010318050d0001091805370001170001171803171803375005030005000d00036c0f052e0d).1
set_option maxHeartbeats 0 in
theorem good9 : sharpCheck (anchor := 17) [([23, 19, 13, 11, 7, 5, 17, 31, 61],24), ([37, 19, 13, 11, 7, 5, 17, 31, 61],38), ([43, 19, 13, 11, 7, 5, 17, 31, 61],44)] 64 [13, 11, 7, 5, 17, 31, 61] 14 packed9 = true := by decide +kernel

def packed10 : SharpCert := (decodeCert 64 3 0x10102030304030100010300010300010304030d00010304030d0e03031205050001050001050603030001090001170001191a030922050d00010900011718031d00011700011718031d36051900011718031d00011700011718031d36051938050942070d1805031c070510070100010b0001050001030001030001030403010001030001190001030001090a03190001353603191a03031e050100013536031d1e030102030324090d00010500013536031d00013500015f01a3033536031d54050524050d1405031c0b0500011e0b031009010605020505).1
set_option maxHeartbeats 0 in
theorem good10 : sharpCheck (anchor := 17) [([13, 11, 7, 5, 17, 31, 61],14)] 64 [17, 31, 61] 3 packed10 = true := by decide +kernel

theorem excluded0 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [1213, 607, 367, 127, 23, 19, 13, 11, 7, 5, 17, 31, 61] [3] 1214 → False := by
  apply sharpSound C _ _ _ _ _ _ good0
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded1 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [23, 19, 13, 11, 7, 5, 17, 31, 61] [3] 24 → False := by
  apply sharpSound C _ _ _ _ _ _ good1
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded0 C
theorem excluded2 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [9133, 8191, 4567, 571, 191, 127, 73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [3] 9134 → False := by
  apply sharpSound C _ _ _ _ _ _ good2
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded3 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [3] 74 → False := by
  apply sharpSound C _ _ _ _ _ _ good3
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded2 C
theorem excluded4 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [37, 19, 13, 11, 7, 5, 17, 31, 61] [3] 38 → False := by
  apply sharpSound C _ _ _ _ _ _ good4
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded3 C
theorem excluded5 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [607, 103, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [3] 608 → False := by
  apply sharpSound C _ _ _ _ _ _ good5
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded6 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [131071, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good6
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded7 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [3] 752 → False := by
  apply sharpSound C _ _ _ _ _ _ good7
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded6 C
theorem excluded8 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [43, 19, 13, 11, 7, 5, 17, 31, 61] [3] 44 → False := by
  apply sharpSound C _ _ _ _ _ _ good8
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded5 C
  · exact excluded7 C
theorem excluded9 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [13, 11, 7, 5, 17, 31, 61] [3] 14 → False := by
  apply sharpSound C _ _ _ _ _ _ good9
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded1 C
  · exact excluded4 C
  · exact excluded8 C
theorem excluded10 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 17) P m) : St P [17, 31, 61] [3] 3 → False := by
  apply sharpSound C _ _ _ _ _ _ good10
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded9 C
theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hm : 256 ≤ padicValNat 2 n) (ht : padicValNat 2 n % 8 = 4) : False := by
  obtain ⟨P,C,start⟩ := initial2 hn hc he hm ht
  exact excluded10 C start
end Case17
end FiveFixed

namespace FiveFixed
namespace Case257
def packed0 : SharpCert := (decodeCert 64 24572 0x110809f00014100010ffedf0ffee0034142030fffdd1080a00506d6ff00017d7e0310809f37a68d013ffdff3ffe80037d7e0310809f1080a0030ffedf1fff800510809f0ae796010ffedf0483cfc501019496c720caa7c801019496c7019496c80306cbe99707dfffe00541000106cbe9d906cbe9da030fffdd1fff800706d6ff16d7a00518df00010480b70480b8030ffedf08d1b9017d7e030bffe70a82d3010480b700017d00013ffdff000102e0cf970298f4ab0103d4b28106b5819a053ffdff02b5cb90037d3ffefe050bffe73f93d6010c80e50c80e6030480b710819e070ffedf1fff800710809f01fbf4f0010ffedf000101bae4dbdf000101bae4dbdf01bae4dbe00303a59bb19f000101bae4dbdf01bae4dbe00303a59bb19f03a59bb1a00301e8bff8dd000106c8c085dd06c8c085de0301b79ffaa107ffe080800941000106c4fba4e106c4fba4e2030fffdd1fff800706efdf26eee007018fff00010480b700010480b70480b8030ffedf00017d0bd2a2013ffdff000102d4b09f02d4b0a003018081e1000101ebcf97000102d4b09f00010297b99707eac8db010297b99703f2d6df0302d4b09f04ebe9b805018081e105c0819a073ffdff01bfffe2057d3ffefe050bffe7000101bfffe101bfffe2030c80e50c80e6030480b7000102d4b09f000102d4b09f02d4b0a00301bfffe10494b082057d000102d4b09f000102d4b09f02d4b0a003018081e100010aa0809f0aa080a00301c080c710cfc99f010aa0809f0aa080a00301c080c701de91f80301ebcf9704f69096010aa0809f37d1ad9f0103abcfdf0dcbd0800503d4b281078081e2073ffefd0494b180070bffe7000107fffe9707fffe980305ffffff068080800301cc80c701cc80c8030480b710819e070ffedf1ffffe0910809f000102d4b09f02d4b0a00301efffff01f080800307ffdf2bff980906c0831ec0840b).1
set_option maxHeartbeats 0 in
theorem good0 : sharpCheck (anchor := 257) [] 64 [24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 24572 packed0 = true := by decide +kernel

def packed1 : SharpCert := (decodeCert 64 6144 0x12da300013cf700012da36a9c05649b000101ed9d01ed9e032da3000117ffff188080030692df0692e0032da303e1b503649b0191c00512df000103abd103abd20302aa9502aa96036a9b000101a8df000101a8df01a8e00305d5e71be4b4016a9b07e8e40776fb01e1980508ff0001018fff000118df18e003018fff0190800305d5e70001018fff00014100014142030fffdd1080a00506efdf06efe003018fff0190800303abd100014142030fffdd0fffde0306efdf00017d7e031ffeff1fff800310809f00011ffe8101a9da90011ffffd3ffe80054100013ffec13ffec2030fffdd1080a00506efdf16f08005018fff00017d00011ffffd1ffffe031ffe811ffe82037d0dba91031ffeff1ffffe0510809f000102d4ad9f000104809df704809df80303ffe09f03ffe0a00303abd2df000102a0828702a082880304809df701cca5e10102a0828702a082880304809df704809df80303ffe09f0bacdaa10102a08287000103eddfbddf03eddfbde00302a0828719e4b5850304809df70bb790bb0103ffe09f0aa080a00703abd2df0babd0f80702d4ad9f07dac4f50501dfffdf04b4ad80054101808dd60104809df7000102a0828702a082880304809df704809df80307abb2ff0babd0f80502d4ad9f05e9ef860301e080a101e080a2030fffdd39d0870507ffdf1880800503abd10babb20702aa9506e5e8073cf700014100014142030fffdd1080a00507ffdf07ffe00304a5c101c2ee93011ffe811ffe82037d7acccc011ffffd000107a081df07a081e0031ffeff3ffefe051ffeff3af8b9051ca5c134fc980301ed9d0692e0052da3007ffb08d0800b04d700014b91029fe3014b914b920303dab504a5c805029abb00010ffedf159fc8011ec0832ebee4050184d3039f90050ba701bda00d).1
set_option maxHeartbeats 0 in
theorem good1 : sharpCheck (anchor := 257) [([24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],24572)] 64 [6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 6144 packed1 = true := by decide +kernel

def packed2 : SharpCert := (decodeCert 64 8192 0x1129f00015b8100013cf70001129f00014f974f98035b8101aa9a07249d000101ed9d01ed9e03129f00015b81000102b9990001038fb9038fba0303d9c5000103d9c503d9c6034bfb00010880c700010fffb71880800503d9c51bd1d2011bd9c51bd9c6034bfb04a5c20501ed9d0692e007129f000106a4ff06a580035b8103a6bc07249d0191c00712df000101958b000101aa99000101a8df01a8e00304c0db000104c0db04c0dc0301958b00010fffb70fffb80303abd100010fffff108080030880c700010880c70880c8030fffb700012582df01feb78a012582df2582e00301d2fcff01f7ffe00503abd11babd20702aa9505d5e80501aa9907808207249d00010fffdd0fffde0303fff7000103ffe7000102b3cf02b3d00310809f000102b3cf02b3d00341000102b3cf02b3d0034142030fffdd1080a00503fff7000103ffe71880800703d9c5000113ff9713ff980310809f000104e79104e792031ffffd1ffffe0341000104e7910001019ae88310e5ceb90104e791019fcf96051ffffd24e790054142030fffdd1080a00507ffdf0183d1cf0104e88f00015fd19529c4b60120b0cb1da2c9015fd195018081e2053b96ed000113ff9b97000168e7000113ff9b9714808480051fbb94ef33bab0880504e88f019fd094070bffe76f8bee012bff9758c8b10703d9c51bd9c60703cad90fa4800912df02f6a4090497000125fb000101c7a100010fffdd0fffde0307ffdf07ffe00304a5c104a5c20301c7a104deb00325fb01ed9e056da1000105ece31c8d8a0116efff16f08003018fff000104e6e104e6e2031ffffd1ffffe0317ffff1880800305ece306fce40525fb000101f7ffdf01f7ffe0030692df1cf7f8036da1078082073b9501ceb40704e701ada00d).1
set_option maxHeartbeats 0 in
theorem good2 : sharpCheck (anchor := 257) [] 64 [8191, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 8192 packed2 = true := by decide +kernel

def packed3 : SharpCert := (decodeCert 64 74 0x101bf000101bf01c00302ef000105cf000151f151f20336fd000136fd36fe0308ff3ffe0504d700013ffd3ffe0304d704d80315f7000108ff01e8e80104fe8104fe820336fd000110809f00014105c29e0105aeff05af80034142030fffdd1080a00507ffdf09effc011acfff1ad0800305aeff00017d00011fe08132909801209dfd209dfe031fe0812499bd037d1fe180051acfff00011fe081000101a09fdf01a09fe0031fe0811fe082037d0001018081e1018081e203209dfd46cfb601018081e100010887fc9f0b96e18e9901068080a087068080a0880301dfffe3f703ead8a79e030887fc9f0ea4d8fd030ff7ffff17fffca005078081e10daa9cd103209dfd01a09fe0051fe0811ef386e20101bfffe101f4fdd1037d3ffefe071acfff3ab1800705aeff1ffffe0710809f00013ab0ff0001018ffe809f018ffe80a00301dad0df01dcddc20315af9f4fe0a00507ffdf1daf80070281ff03fbabc1013ffefd3ffefe031acfff1ad0800305aeff018290db017d01e5eec5011ffeff1ffffe051a81ff1fb1800505b4ff1fb7800908ff3ffe051acf23d00522af3d80070f000112df000112df12e00304970001049704980304e70004d7000116f7000103dab503dab60301c79b01c79c0301ceb301ceb40304e7000106e9df00010995d700010880c707e5b6010995d71196a00506e9df0fffb80504a5c7000103c2eb00010cbd93108080050880c700011ffffd1ffffe030880c70880c80314a4ff1ca5c80502dab90de9e2073ffd79b40304d720b8070ba70003c100011bdf06e2a40113c12fa20529cd58f00f02a50cb60b).1
set_option maxHeartbeats 0 in
theorem good3 : sharpCheck (anchor := 257) [([6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],6144), ([8191, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],8192)] 64 [73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 74 packed3 = true := by decide +kernel

def packed4 : SharpCert := (decodeCert 64 368 0x13f40035900013f00011bb500013ffd3ffe0324a324a40314e31dbc033f1bf60559019a0573000113a113a2030dc50dc60373740301ad06a1015900013aa13aa20302a102fc053b000123cf000104b900011bdf1be00304b904ba030bdb00011bdf000118fd18fe0307ad07ae0303f1000107ad000118fd00013fa33fa40318fd18fe0307ad20ac0503f10ba0051bdf1fd20504b9000117b717b80303f103f2031bdf000117b704af0108f3000106c0dd06c0de033fa33fa40308f33eb40317b720ac0503f1000108f308f40317b700013fa300010282f70282f80304bde504b7a301029dc100010a82cbff0a82cc800305bd848105bd8482031ffffd1ffffe03029dc1029dc2030ef19d118ee00506f19f45cba30106c0dd14ddeb053fa304fd8a0508f300010282f70282f80304bde501a894db013ffdff3ffe80037d7e031ffeff1fff800310809f2cb983010ec0bd1ec0de0548970681980517b75fd00703f11baa051bdf378a0704b9209a050bdb2bf60717f3288a070bf92fca0505c300011bdf1be00339c739c80359000118fd00010281ff00010281ff0282800304fe810780820518fd18fe0326ff3ffe0504b90001378900010281ff0282800305bdff05be800304b93bc40535e73aa20502dd08fc070f03c80b).1
set_option maxHeartbeats 0 in
theorem good4 : sharpCheck (anchor := 257) [] 64 [367, 103, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 368 packed4 = true := by decide +kernel

def packed5 : SharpCert := (decodeCert 64 524288 0x109b4b9609de60109b4b909b4ba037d000136c9c500014ff28139b78e01308fdf308fe0034ff2814ff2820336c9c50186bbc80509b4b90001308fdf308fe0034ff2814ff2820336c9c5000102cba3d702cba3d803308fdf000102cba3d706e3adfe010dfffe970dfffe9803308fdf02fbb3b8054ff281000103c0fba88703c0fba8880301c7a3efff000103c0fba887000101c0c0b7f701c0c0b7f80303c0fba88703c0fba8880301c7a3efff05889f98880501b2d4dcc702f9f8ccc80503cba5b908ae87d30336c9c501b6cba80709b4b956a5e2057d3ffefe071096c10001308fdf00017ec4877ec48803308fdf308fe0030186bbc701b6cba80509b4b91f91b701308fdf308fe0030186bbc70aefb50101ccdfcf000115b2dcc7000101a6b4afff000101a6b4afff01a6b4b080032fff000101a6b4afff000101a6b4afff028cebc0ff032fff01a6b4e0800510cffd000101a6b4afff000101a6b4afff01d2e8bddc032fff000101a6b4afff000118f6e099d572d29be7a00101a6b4afff1a9d94c9d6052fff01a6b4e0800510cffd01a6c5affe0701c0afe7f909b6d8aab3012fff000112a8ff9a9f00011a9d94c9d52cc693e3f6052fff02ead9a2d30301c0c0b7f701c0c0e7f80506baf3f4cf09a1e98cc80b01ccdfcf16ffbc98057ec487000119fd98870001019da1ffff019da280800317fe809f31fb98a80501b6cba70481ef800709b4b9018ff082057d0001308fdf00017ec4877ec48803308fdf308fe0034ff28100010581bbf70581bbf8037ec4877ec48803308fdf00010581bbf70581bbf8037ec487000107fffe970ce9f4dd0105ffffff0dfffe9805308fdf01aed3e8054ff28101cbfdf40536c9c503f7f6d30103b4dca703b4dca80301ccdfcf00010681fbff000148dfdff7000103fd87edff03fd87ee800348dfdff748dfdff80357cf869f01a0aee698053fd0fddf75a2c88c030681fbff07adedba0311fe809f17fffca00503b4dca7000101a6b4afff000110d7cae887000101a6b4afff11fdff98880501c0c0e7f70001029dd589d5029dd589d60317ffbfbfff17ffbfc0800301c0c0e7f701c0c0e7f80306baf3f4cf09a1e98cc80701ccdfcf09b9a1db057ec4870001019da1ffff019da280800317fe809f17fe80a00301b6cba70481ef800709b4b904fac4d7017d01c080e00b1096c119cbfa070fe8bd29b4b809).1
set_option maxHeartbeats 0 in
theorem good5 : sharpCheck (anchor := 257) [] 64 [524287, 391711, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 524288 packed5 = true := by decide +kernel

def packed6 : SharpCert := (decodeCert 64 131072 0x1088bdf088be00307f4bf0001410001414203088b9d00010fe8bd0fe8be034107a3af011097bf1097c0030fe8bd0fe8be03414203088b9d088be00507f4bf1080a00706e99700017d000109b4b9000120acfd20acfe03169cc7169cc80309b4b909b4ba037d09b5b8051ffeff1ffffe05088bdf00014ff2814ff2820336c9c536c9c60309b5b709b5b8031096c11096c2030fe8bd00088bdf1afdaa0507f4bf000129b4b75cd5bb01169cc70001308fdf308fe003709eff000103b4dca703b4dca80302cba3d702cba3d803308fdf000103b4dca703b4dca80302cba3d7018affb60107fffe97000106c8dfffff0b9891aa9a0106c8dfffff06c8e080800301afa0809f07f88080a00505ffffff0dfffe9805308fdf02fbb3b805709eff01a0aee005169cc70186bbc80509b4b90001709eff018387cf01308fdf01c8fbb301709eff01a0aee005169cc77ff2c10102cba3d70001089f96e70fabb884010dcba99713fe9eab01089f96e715eac0800509fe828700010187b7bfff000101a6b4afff26b9c2ed0101a6b4afff01a6b4b080032fff000101a6b4afff04cdb6e8c6012fff01a6b4e08005048080929f0daffbf5e60103d096fddf08f6cbf080091fe8c28701a7a08288050dfffe97209d97880701b6cba70481ef800509b4b9018ff082071ffffd3fd18007411ee5f201169cc70001709eff000102cba3d702cba3d803308fdf000102cba3d700010dfffe970dfffe9803308fdf02fbb3b805709eff01a0aee005169cc70186bbc80529b4b70001029d9ae7029d9ae8030681fbff0681fc800311fe809f16ff93e20307dfffdf08a8caaa03413fd1c207088b9d000102cba3d702cba3d803308fdf000102cba3d704a2c8c3010dfffe970dfffe9803308fdf02fbb3b8050186bbc701b6cba80519cbf904a9d9b90117f49d6985cd0507f4bf39b4d80906e99716e9b8070196c70ff4a007).1
set_option maxHeartbeats 0 in
theorem good6 : sharpCheck (anchor := 257) [([524287, 391711, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],524288)] 64 [131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 131072 packed6 = true := by decide +kernel

def packed7 : SharpCert := (decodeCert 64 12242 0x106c0dd06c0de032cb70001088bdf088be00307f4bf0001410001414203088b9d00010fe8bd0fe8be0341000109b4b909b4ba031097bf1097c0030fe8bd0fe8be03414203088b9d088be00507f4bf1080a00706e9970eddd8050196c7000282f700014100014142030fffdd1080a00506e997000109b4b909b4ba037d00014ff2814ff2820336c9c536c9c60309b4b923ecfe0136c9c5000102fbb3b702fbb3b8034ff281000116f49e8116f49e820336c9c50186bbc80509b4b93ffe80057d09b5b8051ffeff1ffffe0510809f000102fbb3b702fbb3b8030186bbc70186bbc80339b4d739b4d80306e99716e9b8050196c770f8b3017d00014ff2814badbf01308fdf308fe0034ff2814ff282033ffdff00010dfffe970dfffe9803308fdf169ae0ee01018ff08101bfffe2057d018ff180071ffeff1ffffe0510809f00010dfffe970dfffe9803308fdf11ffa9b20101bff09f01f080800507ffdf188080050282f70a82d80704ea9d0cc4cb0712eb06f3ba010ff49f00011ffffd1ffffe03088bdf00010fe8bd000125d49f25d4a003308fdf308fe003018ff081018ff082031097bf1bcfd00125d49f000158efe724fefe010581bbf70581bbf80358efe758efe80325d49f7ec48805308fdf000158efe700010581bbf70581bbf80358efe758efe80325d49f00012df72df80307ffd09f07ffd0a0030581bbf70581bbf80358efe7000107ffd09f00012df709df96d20101a7a0828701a7a08288032df72df80307ffd09f07fffe980505daabdf0dd9fc800525d49f01d8ec9005308fdf01aed3e80701a087c101f5ebc2070fe8bd2683a505088bdf17f49e050ff49f188080050282f70001018ff081018ff082031ffffd1ffffe031a82f71a82f80304fd8916f4a20720ab5fd007).1
set_option maxHeartbeats 0 in
theorem good7 : sharpCheck (anchor := 257) [([131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],131072)] 64 [12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 12242 packed7 = true := by decide +kernel

def packed8 : SharpCert := (decodeCert 64 128 0x13b00010f00011b00017d00011b019a0502a104e70102a102a2033b000101ef01f0030af5000101830bfa05069d00010ce500010183000104a1000101ef000109b509b603109510960311e109870104a100011095109603168316840301ef17f4070af500012889000109b509b603109500013397339803169b169c0309b5000120ab000166b566b6033fa3000166b5000102a5d502a5d60366b566b6033fa301a5da0520ab5fd005169b000112eb000106ed9506ed960312eb12ec0320ab00169b49b40709b53ffe07109519cc0517f3288a050af53380050183128c09069d14880702dd08fc050f038a0937000102ed02ee0337380377000101bf01c00308cf000109b5000104950001049504960309b50dcc0521f7000121f721f80304a100012699269a030ce5000112a900010196c70196c80306ed9506ed96033789378a0312a912aa0309b5000101a5d94e850101a5d901a5da03249d000103b4d103b4d20302a5d504c8e70301a5d908ff9f0108a7ef098dcb010fb09d0fb09e0308a7ef08a7f0030fd88f000168dff72892930119ca83000164f3d9000129d6df9f2ec8ca011ddfa0ff47b680a00564f3d902998cd4034dc68101b2b9dc0545c68301c7f080070780811f808207249d01c9f80512a902a3900109b501e5d80932ff4ee0070a8f46c60b01af0a800535000104a100010ce52d9a010bf51cfe070902bc0d).1
set_option maxHeartbeats 0 in
theorem good8 : sharpCheck (anchor := 257) [([12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],12242)] 64 [127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 128 packed8 = true := by decide +kernel

def packed9 : SharpCert := (decodeCert 64 8192 0x109fec7000101c5f9000109fec70bc4c2051ffeff000101c5f9000109fdc91f94910101c5f9000109fdc90bc3c4057d40ccf3011789831789840334babb34babc0301c5f9000109fdc9000134babb000101d5e99d01d5e99e03178983000101d5e99d0001019187fb850001019187fb85019187fb86036bdcfbfd01fce4f7840517898301ecf2a20534babb0181b3ae0501c5f942f8b0013680b53680b60309fdc93ffe80077d0bc4c2071ffeff2bc3c2090d98f904effb0101c5f9000109fec7000134babb0bbbb0df010185dedf000107fba69edf07fba69ee00303c2da9d04c8b8fe051789830fa4ace80134babb019083860501c5f918bdbc88013680b53ab8970309fec73ffefe071ffeff000101b8b8bf000101b8b8bf01b8b8c00302a0bfdf000101b8b8bf000101b8b8bf01b8b8c00302a0bfdf03d8f8a0050185dedf00010286b0e1000101b8b8bf00010286b0e100010286b0e10286b0e20301b8b8bf03bee9a20502a0bfdf00010286c7dd000101b8b8bf000102a4bfff02a4c080030bfcc0810bfcc082030286c7dd06aecbcc010286c7dd0286c7de0301b8b8bf03bf809e0502a0bfdf05dfbffe070185dedf06e587e20901bde7d7000102a0bfdf00010bfcc0810bfcc0820303bf809d01cc83f2010bfcc0810a948e870102a48cb713839481010bfcc0810ea0ccba0503bf809d0fbbc0a00502a0bfdf05dfbffe050185dedf000102a48cb712f3e6e70102a48cb702a48cb8030fbbc09f11dfccd80502a0bfdf33babae60102a48cb700017efce7df7efce7e00311dbffff14808cb8050185dedf03e4d7d90501bde7d704e486980702fbf9c70998b8a00b0d98f938dcbc0902e7a5000101d5e99d01d5e99e034bc3bf5fc2860301c5f9000139fde73bc3e205038fdf000102e0809f02e080a0030cafff49bdc80d).1
set_option maxHeartbeats 0 in
theorem good9 : sharpCheck (anchor := 257) [] 64 [8191, 6007, 1471, 1213, 751, 607, 127, 103, 47, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 8192 packed9 = true := by decide +kernel

def packed10 : SharpCert := (decodeCert 64 128 0x1029300010587079c0547000105870001029300010587079c054705d005018f000105b10001028107b4050385000105b1000102810b9d0105b1000134bf34c00302810bcd0503850aba0747000123b723b8030281000123b700014cb3000101ccaf01ccb0034cb34cb40318fd000103d2a1000103d2a103d2a2030780810ad2a40518fd18fe0326ff018cb2071187000165b101fcc60126ff001187019dba0723b747aa05028125ba0503850001118700013ffd3ffe03118711880328bf39c8054705d007018f05800701ef0001248b248c0315bb15bc034700010b9f0ba0031bdf1be003118700010b9f0ba0031bdf1be003118711880329873a9005110001248b000118fd000126ff3ffe05248b248c0316953aa2057d00010b9f0ba0031bdf000117e1000134d134d20317e117e20318fd000117e117e20318fd18fe030b9f000134d1000134d134d20317e1000134d1000101bdf701bdf80304e79d04e79e0301ccaf05aa930334d134d20317e14cb40518fd1caf0117e1000116c28700010effff000124d987000157a2c57bfbce0510fffd0001018cb083018cb0840310fffd11d8ab030effff39dbc70516c28725c2880501bdf700010effff000110b4b510b4b60324d987000157a2c5000110b4b5000133cfdd000133cfdd33cfde0310b4b54484940524d987000168dd9b68dd9c0357a2c5018cb0840710fffd03db8a920133cfdd04eda5e20133cfdd33cfde03019db08101d0ffe0050effff019bfbcc0917ffff2780800506e89f1ee8a00717e133cc0318fd30e0050b9f70d2091bdf57e0093b9f57800501ef058a0901ef05b809).1
set_option maxHeartbeats 0 in
theorem good10 : sharpCheck (anchor := 257) [([8191, 6007, 1471, 1213, 751, 607, 127, 103, 47, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],8192)] 64 [127, 103, 47, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 128 packed10 = true := by decide +kernel

def packed11 : SharpCert := (decodeCert 64 24 0x10900010d00010918050d00010d0e030900010d00010900012300012700012728030d00010d0e030964090d00010d0e030930093700011700011100010ce50001078f13f60511120302ed03800501d701d803174e031700011112037d7e0301ef01f00301d7000147480302ff000147000111871188030997000110a110a2030bbd0bbe03118700010bbd0001249d249e0310a10001249d00011ffffd1ffffe031f80811f808203249d2d8f0310a134c0050bbd1be00511871cc60509971aa0051fa728c0054748031100010bbd0bbe031a9f1aa0031fa71fa8034700011187000126ff2780031187118803099700010bbd00011bc1000118fd00010780810780820318fd18fe031bc134c0050bbd27800511876bc6011bc11bc2030bbd00010780810780820318fd000101b7df00014142030fffdd0fffde0306c7ff06c8800301b7df01b7e0030798ff08d0e0051bc100010bc4c14adc95011789831789840334babb3ef2a2030bc4c10bc4c2031ffeff000102d0b685000107b4bc9d07b4bc9e032bc3c102fbf9c8051fb4c14af884070bbd3ffe0711871cc605099725de071fef3a9007115a0502ed03c80701d704d8051700170288073768070900010f1003370001770001350001090017000101cd000101ad00013b0001058705880303b703b8030f0001af0ad9010587000139c739c80304f70a80055705d00d1d002302ca0f0d720d).1
set_option maxHeartbeats 0 in
theorem good11 : sharpCheck (anchor := 257) [([73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],74), ([367, 103, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],368), ([127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],128), ([127, 103, 47, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61],128)] 64 [23, 19, 13, 7, 5, 11, 43, 257, 31, 61] 24 packed11 = true := by decide +kernel

def packed12 : SharpCert := (decodeCert 64 38 0x11700011718031d00011700013f40031718031d36050100011718031d00011700011718031d36050120051700013f40031700015900013f019a051718031d00013f00011d00015900013f01b8071700015900013f0001090a030185000135000101b3000147000108ff09800310951096037100011095000110ef10f00320ab20ac0316d1490108ff1fd205109510960371118805178117f4050bf90bfa0305c305c40347480302ef03b80565000102ab02ac03049d049e03590001229b000108ff2b9c0539c739c80347000108ff000110ef10f00318fd000110ef10f00318fd18fe031dff00014cb34cb40318fd00011dff36fe0508ff3ffe071187000129ed000129ed29ee031dff00011dff1e800308ff00013bc3000110ef00013bc3000110ef4cb40518fd000110ef000103b2c9000106ef9106ef920310ef03c3ba0518fd29ee051dff000101ccaf01ccb0034cb3000103999b11c201039ab100011ffffd1ffffe0317ffff1880800306b3cd06b3ce034cb30780820718fd02aec0010798ff079980031dff0183b20708ff018cb20b118761f609298743900704af04f8053f04f00d1701b2071d7607195007095a0b).1
set_option maxHeartbeats 0 in
theorem good12 : sharpCheck (anchor := 257) [] 64 [37, 19, 13, 7, 5, 11, 43, 257, 31, 61] 38 packed12 = true := by decide +kernel

def packed13 : SharpCert := (decodeCert 64 8 0x10500010b00010512050300010300011700010500010506030322070d0001050001030001090a03190001191a030500011f20030324070d18070316070100010506031d1e031112030102030300010b00011100011112030500011718031718031300010b00011718031718031f2003110001494a030538090300011f00011700010d00010900010d000109180537500709000d0003540b0100011718030b00011718031718030b0c032f00011718031700011701dd0101d701d803414203028d028e0377000104a700010bbd0bbe031a9f1aa00323cf23d0037705a0051701900517300523000117000104dd04de0303df03e0031700010385000107a100012f9f1da10107a136c20503850aa80501d704de0503f703f8032354071d000104bf0001118726c80104bf15c80501cb000106cd0cda07116c09013e07032e0d05160b).1
set_option maxHeartbeats 0 in
theorem good13 : sharpCheck (anchor := 257) [([23, 19, 13, 7, 5, 11, 43, 257, 31, 61],24), ([37, 19, 13, 7, 5, 11, 43, 257, 31, 61],38)] 64 [7, 5, 11, 43, 257, 31, 61] 8 packed13 = true := by decide +kernel

def packed14 : SharpCert := (decodeCert 64 3 0x1030001030403050a050100010900010c05020505).1
set_option maxHeartbeats 0 in
theorem good14 : sharpCheck (anchor := 257) [([7, 5, 11, 43, 257, 31, 61],8)] 64 [11, 43, 257, 31, 61] 3 packed14 = true := by decide +kernel

theorem excluded0 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 24572 → False := by
  apply sharpSound C _ _ _ _ _ _ good0
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded1 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 6144 → False := by
  apply sharpSound C _ _ _ _ _ _ good1
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded0 C
theorem excluded2 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [8191, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good2
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded3 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 74 → False := by
  apply sharpSound C _ _ _ _ _ _ good3
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded1 C
  · exact excluded2 C
theorem excluded4 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [367, 103, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 368 → False := by
  apply sharpSound C _ _ _ _ _ _ good4
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded5 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [524287, 391711, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good5
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded6 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good6
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded5 C
theorem excluded7 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 12242 → False := by
  apply sharpSound C _ _ _ _ _ _ good7
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded6 C
theorem excluded8 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good8
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded7 C
theorem excluded9 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [8191, 6007, 1471, 1213, 751, 607, 127, 103, 47, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good9
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded10 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [127, 103, 47, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good10
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded9 C
theorem excluded11 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 24 → False := by
  apply sharpSound C _ _ _ _ _ _ good11
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded3 C
  · exact excluded4 C
  · exact excluded8 C
  · exact excluded10 C
theorem excluded12 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [37, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 38 → False := by
  apply sharpSound C _ _ _ _ _ _ good12
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded13 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [7, 5, 11, 43, 257, 31, 61] [3] 8 → False := by
  apply sharpSound C _ _ _ _ _ _ good13
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded11 C
  · exact excluded12 C
theorem excluded14 {m : ℕ} {P : Finset ℕ} (C : Ctx (anchor := 257) P m) : St P [11, 43, 257, 31, 61] [3] 3 → False := by
  apply sharpSound C _ _ _ _ _ _ good14
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded13 C
theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hm : 256 ≤ padicValNat 2 n) (ht : padicValNat 2 n % 16 = 8) : False := by
  obtain ⟨P,C,start⟩ := initial3 hn hc he hm ht
  exact excluded14 C start
end Case257
end FiveFixed

/- A unitary perfect integer cannot have 3 as its only repeated odd prime
when the exponent at 3 is exactly five. -/
namespace FiveClosure

theorem exponent_five_excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5) : False := by
  by_cases hsmall : padicValNat 2 n < 256
  · exact small_excluded hn hc he hsmall
  have hm : 256 ≤ padicValNat 2 n := Nat.le_of_not_gt hsmall
  obtain ⟨P,hP,h3,E⟩ := value_balance hn hc he
  rcases partition hP h3 E with h | h | h | h | h
  · exact FiveHigh.Case0.excluded hn hc he hm (Or.inr h)
  · exact FiveFixed.Case5.excluded hn hc he hm h
  · exact FiveFixed.Case17.excluded hn hc he hm h
  · exact FiveFixed.Case257.excluded hn hc he hm h
  · exact FiveHigh.Case0.excluded hn hc he hm (Or.inl h)

end FiveClosure

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hc he _ _ _ _
  exact (FiveClosure.exponent_five_excluded hn hc he).elim
