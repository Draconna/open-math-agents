import OMAReductions.R_oeis_a317518_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Intervals

/-!
The finite count in Robert Schoenfield's OEIS A317518 conjecture is verified.
Every highly composite number is supported on the smallest primes, with
nonincreasing prime exponents. The least integer attaining a given divisor
count is a highly composite number. These observations allow exact checking
of all bounded exponent lists, using a balanced tree of 266 divisor records.
Of these records, 120 have a square gap to the least square above them.
-/

namespace CompositeRecordSearch

private abbrev Pair := ℕ × ℕ

private inductive Index where
  | record (value : Pair)
  | split (pivot : ℕ) (below above : Index)

private def query (n : ℕ) : Index → Pair
  | .record pair => pair
  | .split pivot lo hi => if n < pivot then query n lo else query n hi

private def entries : Index → List Pair
  | .record pair => [pair]
  | .split _ lo hi => entries lo ++ entries hi

private theorem query_member (n : ℕ) (tree : Index) : query n tree ∈ entries tree := by
  induction tree with
  | record pair => simp [query, entries]
  | split p low high left right =>
    simp only [query, entries, List.mem_append]
    split
    · exact Or.inl left
    · exact Or.inr right

private def endpoint : ℕ := 7675044034503567507122937600

private def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

private def candidates : List ℕ → ℕ → ℕ → List Pair
  | [], _, _ => [(1,1)]
  | p :: tail, limit, budget =>
    if limit = 0 then [(1,1)] else
      (List.range (limit+1)).flatMap fun e =>
        if p^e ≤ budget then (candidates tail e (budget / p^e)).map fun (n,t) => (p^e*n,(e+1)*t)
        else []

private def branchFor (tail : List ℕ) (budget a b : ℕ) : List Pair :=
  let leading := 2^a*3^b
  (candidates tail b (budget / leading)).map fun (n,t) =>
    (leading*n,(a+1)*(b+1)*t)

private def branch (a b : ℕ) : List Pair :=
  branchFor (primes.drop 2) endpoint a b

private def recordTree : Index := 
  .split 6064949221531200
    (.split 1102701600
      (.split 332640
        (.split 1680
          (.split 60
            (.split 12
              (.split 4
                (.split 2
                  (.record (1, 1))
                  (.record (2, 2)))
                (.split 6
                  (.record (4, 3))
                  (.record (6, 4))))
              (.split 36
                (.split 24
                  (.record (12, 6))
                  (.record (24, 8)))
                (.split 48
                  (.record (36, 9))
                  (.record (48, 10)))))
            (.split 360
              (.split 180
                (.split 120
                  (.record (60, 12))
                  (.record (120, 16)))
                (.split 240
                  (.record (180, 18))
                  (.record (240, 20))))
              (.split 840
                (.split 720
                  (.record (360, 24))
                  (.record (720, 30)))
                (.split 1260
                  (.record (840, 32))
                  (.record (1260, 36))))))
          (.split 27720
            (.split 10080
              (.split 5040
                (.split 2520
                  (.record (1680, 40))
                  (.record (2520, 48)))
                (.split 7560
                  (.record (5040, 60))
                  (.record (7560, 64))))
              (.split 20160
                (.split 15120
                  (.record (10080, 72))
                  (.record (15120, 80)))
                (.split 25200
                  (.record (20160, 84))
                  (.record (25200, 90)))))
            (.split 83160
              (.split 50400
                (.split 45360
                  (.record (27720, 96))
                  (.record (45360, 100)))
                (.split 55440
                  (.record (50400, 108))
                  (.record (55440, 120))))
              (.split 166320
                (.split 110880
                  (.record (83160, 128))
                  (.record (110880, 144)))
                (.split 221760
                  (.record (166320, 160))
                  (.split 277200
                    (.record (221760, 168))
                    (.record (277200, 180))))))))
        (.split 17297280
          (.split 2882880
            (.split 720720
              (.split 554400
                (.split 498960
                  (.record (332640, 192))
                  (.record (498960, 200)))
                (.split 665280
                  (.record (554400, 216))
                  (.record (665280, 224))))
              (.split 1441440
                (.split 1081080
                  (.record (720720, 240))
                  (.record (1081080, 256)))
                (.split 2162160
                  (.record (1441440, 288))
                  (.record (2162160, 320)))))
            (.split 7207200
              (.split 4324320
                (.split 3603600
                  (.record (2882880, 336))
                  (.record (3603600, 360)))
                (.split 6486480
                  (.record (4324320, 384))
                  (.record (6486480, 400))))
              (.split 10810800
                (.split 8648640
                  (.record (7207200, 432))
                  (.record (8648640, 448)))
                (.split 14414400
                  (.record (10810800, 480))
                  (.record (14414400, 504))))))
          (.split 122522400
            (.split 43243200
              (.split 32432400
                (.split 21621600
                  (.record (17297280, 512))
                  (.record (21621600, 576)))
                (.split 36756720
                  (.record (32432400, 600))
                  (.record (36756720, 640))))
              (.split 73513440
                (.split 61261200
                  (.record (43243200, 672))
                  (.record (61261200, 720)))
                (.split 110270160
                  (.record (73513440, 768))
                  (.record (110270160, 800)))))
            (.split 294053760
              (.split 183783600
                (.split 147026880
                  (.record (122522400, 864))
                  (.record (147026880, 896)))
                (.split 245044800
                  (.record (183783600, 960))
                  (.record (245044800, 1008))))
              (.split 551350800
                (.split 367567200
                  (.record (294053760, 1024))
                  (.record (367567200, 1152)))
                (.split 698377680
                  (.record (551350800, 1200))
                  (.split 735134400
                    (.record (698377680, 1280))
                    (.record (735134400, 1344)))))))))
      (.split 2248776129600
        (.split 64250746560
          (.split 5587021440
            (.split 2327925600
              (.split 2095133040
                (.split 1396755360
                  (.record (1102701600, 1440))
                  (.record (1396755360, 1536)))
                (.split 2205403200
                  (.record (2095133040, 1600))
                  (.record (2205403200, 1680))))
              (.split 3491888400
                (.split 2793510720
                  (.record (2327925600, 1728))
                  (.record (2793510720, 1792)))
                (.split 4655851200
                  (.record (3491888400, 1920))
                  (.record (4655851200, 2016)))))
            (.split 20951330400
              (.split 10475665200
                (.split 6983776800
                  (.record (5587021440, 2048))
                  (.record (6983776800, 2304)))
                (.split 13967553600
                  (.record (10475665200, 2400))
                  (.record (13967553600, 2688))))
              (.split 41902660800
                (.split 27935107200
                  (.record (20951330400, 2880))
                  (.record (27935107200, 3072)))
                (.split 48886437600
                  (.record (41902660800, 3360))
                  (.record (48886437600, 3456))))))
          (.split 293318625600
            (.split 128501493120
              (.split 80313433200
                (.split 73329656400
                  (.record (64250746560, 3584))
                  (.record (73329656400, 3600)))
                (.split 97772875200
                  (.record (80313433200, 3840))
                  (.record (97772875200, 4032))))
              (.split 160626866400
                (.split 146659312800
                  (.record (128501493120, 4096))
                  (.record (146659312800, 4320)))
                (.split 240940299600
                  (.record (160626866400, 4608))
                  (.record (240940299600, 4800)))))
            (.split 963761198400
              (.split 481880599200
                (.split 321253732800
                  (.record (293318625600, 5040))
                  (.record (321253732800, 5376)))
                (.split 642507465600
                  (.record (481880599200, 5760))
                  (.record (642507465600, 6144))))
              (.split 1606268664000
                (.split 1124388064800
                  (.record (963761198400, 6720))
                  (.record (1124388064800, 6912)))
                (.split 1686582097200
                  (.record (1606268664000, 7168))
                  (.split 1927522396800
                    (.record (1686582097200, 7200))
                    (.record (1927522396800, 7680))))))))
        (.split 97821761637600
          (.split 18632716502400
            (.split 6746328388800
              (.split 3373164194400
                (.split 3212537328000
                  (.record (2248776129600, 8064))
                  (.record (3212537328000, 8192)))
                (.split 4497552259200
                  (.record (3373164194400, 8640))
                  (.record (4497552259200, 9216))))
              (.split 9316358251200
                (.split 8995104518400
                  (.record (6746328388800, 10080))
                  (.record (8995104518400, 10368)))
                (.split 13492656777600
                  (.record (9316358251200, 10752))
                  (.record (13492656777600, 11520)))))
            (.split 46581791256000
              (.split 27949074753600
                (.split 26985313555200
                  (.record (18632716502400, 12288))
                  (.record (26985313555200, 12960)))
                (.split 32607253879200
                  (.record (27949074753600, 13440))
                  (.record (32607253879200, 13824))))
              (.split 55898149507200
                (.split 48910880818800
                  (.record (46581791256000, 14336))
                  (.record (48910880818800, 14400)))
                (.split 65214507758400
                  (.record (55898149507200, 15360))
                  (.split 93163582512000
                    (.record (65214507758400, 16128))
                    (.record (93163582512000, 16384)))))))
          (.split 866421317361600
            (.split 288807105787200
              (.split 195643523275200
                (.split 130429015516800
                  (.record (97821761637600, 17280))
                  (.record (130429015516800, 18432)))
                (.split 260858031033600
                  (.record (195643523275200, 20160))
                  (.record (260858031033600, 20736))))
              (.split 577614211574400
                (.split 391287046550400
                  (.record (288807105787200, 21504))
                  (.record (391287046550400, 23040)))
                (.split 782574093100800
                  (.record (577614211574400, 24576))
                  (.record (782574093100800, 25920)))))
            (.split 1732842634723200
              (.split 1444035528936000
                (.split 1010824870255200
                  (.record (866421317361600, 26880))
                  (.record (1010824870255200, 27648)))
                (.split 1516237305382800
                  (.record (1444035528936000, 28672))
                  (.record (1516237305382800, 28800))))
              (.split 2888071057872000
                (.split 2021649740510400
                  (.record (1732842634723200, 30720))
                  (.record (2021649740510400, 32256)))
                (.split 3032474610765600
                  (.record (2888071057872000, 32768))
                  (.split 4043299481020800
                    (.record (3032474610765600, 34560))
                    (.record (4043299481020800, 36864))))))))))
    (.split 18594267025475980238400
      (.split 9200527969062830400
        (.split 224403121196654400
          (.split 36389695329187200
            (.split 18194847664593600
              (.split 10108248702552000
                (.split 8086598962041600
                  (.record (6064949221531200, 40320))
                  (.record (8086598962041600, 41472)))
                (.split 12129898443062400
                  (.record (10108248702552000, 43008))
                  (.record (12129898443062400, 46080))))
              (.split 24259796886124800
                (.split 20216497405104000
                  (.record (18194847664593600, 48384))
                  (.record (20216497405104000, 49152)))
                (.split 30324746107656000
                  (.record (24259796886124800, 51840))
                  (.record (30324746107656000, 53760)))))
            (.split 74801040398884800
              (.split 60649492215312000
                (.split 48519593772249600
                  (.record (36389695329187200, 55296))
                  (.record (48519593772249600, 57600)))
                (.split 72779390658374400
                  (.record (60649492215312000, 61440))
                  (.record (72779390658374400, 62208))))
              (.split 112201560598327200
                (.split 106858629141264000
                  (.record (74801040398884800, 64512))
                  (.record (106858629141264000, 65536)))
                (.split 149602080797769600
                  (.record (112201560598327200, 69120))
                  (.record (149602080797769600, 73728))))))
          (.split 1346418727179926400
            (.split 673209363589963200
              (.split 374005201994424000
                (.split 299204161595539200
                  (.record (224403121196654400, 80640))
                  (.record (299204161595539200, 82944)))
                (.split 448806242393308800
                  (.record (374005201994424000, 86016))
                  (.record (448806242393308800, 92160))))
              (.split 897612484786617600
                (.split 748010403988848000
                  (.record (673209363589963200, 96768))
                  (.record (748010403988848000, 98304)))
                (.split 1122015605983272000
                  (.record (897612484786617600, 103680))
                  (.record (1122015605983272000, 107520)))))
            (.split 3066842656354276800
              (.split 2244031211966544000
                (.split 1795224969573235200
                  (.record (1346418727179926400, 110592))
                  (.record (1795224969573235200, 115200)))
                (.split 2692837454359852800
                  (.record (2244031211966544000, 122880))
                  (.record (2692837454359852800, 124416))))
              (.split 4488062423933088000
                (.split 4381203794791824000
                  (.record (3066842656354276800, 129024))
                  (.record (4381203794791824000, 131072)))
                (.split 6133685312708553600
                  (.record (4488062423933088000, 138240))
                  (.split 8976124847866176000
                    (.record (6133685312708553600, 147456))
                    (.record (8976124847866176000, 153600))))))))
        (.split 395622702669701707200
          (.split 55203167814376982400
            (.split 27601583907188491200
              (.split 15334213281771384000
                (.split 12267370625417107200
                  (.record (9200527969062830400, 161280))
                  (.record (12267370625417107200, 165888)))
                (.split 18401055938125660800
                  (.record (15334213281771384000, 172032))
                  (.record (18401055938125660800, 184320))))
              (.split 36802111876251321600
                (.split 30668426563542768000
                  (.record (27601583907188491200, 193536))
                  (.record (30668426563542768000, 196608)))
                (.split 46002639845314152000
                  (.record (36802111876251321600, 207360))
                  (.record (46002639845314152000, 215040)))))
            (.split 131874234223233902400
              (.split 92005279690628304000
                (.split 73604223752502643200
                  (.record (55203167814376982400, 221184))
                  (.record (73604223752502643200, 230400)))
                (.split 110406335628753964800
                  (.record (92005279690628304000, 245760))
                  (.record (110406335628753964800, 248832))))
              (.split 263748468446467804800
                (.split 184010559381256608000
                  (.record (131874234223233902400, 258048))
                  (.record (184010559381256608000, 276480)))
                (.split 368021118762513216000
                  (.record (263748468446467804800, 294912))
                  (.record (368021118762513216000, 307200))))))
          (.split 2373736216018210243200
            (.split 1186868108009105121600
              (.split 659371171116169512000
                (.split 527496936892935609600
                  (.record (395622702669701707200, 322560))
                  (.record (527496936892935609600, 331776)))
                (.split 791245405339403414400
                  (.record (659371171116169512000, 344064))
                  (.record (791245405339403414400, 368640))))
              (.split 1582490810678806828800
                (.split 1318742342232339024000
                  (.record (1186868108009105121600, 387072))
                  (.record (1318742342232339024000, 393216)))
                (.split 1978113513348508536000
                  (.record (1582490810678806828800, 414720))
                  (.record (1978113513348508536000, 430080)))))
            (.split 5934340540045525608000
              (.split 3956227026697017072000
                (.split 3164981621357613657600
                  (.record (2373736216018210243200, 442368))
                  (.record (3164981621357613657600, 460800)))
                (.split 4747472432036420486400
                  (.record (3956227026697017072000, 491520))
                  (.record (4747472432036420486400, 497664))))
              (.split 11868681080091051216000
                (.split 7912454053394034144000
                  (.record (5934340540045525608000, 516096))
                  (.record (7912454053394034144000, 552960)))
                (.split 15824908106788068288000
                  (.record (11868681080091051216000, 589824))
                  (.split 17407398917466875116800
                    (.record (15824908106788068288000, 614400))
                    (.record (17407398917466875116800, 622080)))))))))
      (.split 14782442285253404289528000
        (.split 557828010764279407152000
          (.split 74377068101903920953600
            (.split 37188534050951960476800
              (.split 30990445042459967064000
                (.split 23737362160182102432000
                  (.record (18594267025475980238400, 645120))
                  (.record (23737362160182102432000, 663552)))
                (.split 34814797834933750233600
                  (.record (30990445042459967064000, 688128))
                  (.record (34814797834933750233600, 691200))))
              (.split 55782801076427940715200
                (.split 52222196752400625350400
                  (.record (37188534050951960476800, 737280))
                  (.record (52222196752400625350400, 746496)))
                (.split 61980890084919934128000
                  (.record (55782801076427940715200, 774144))
                  (.record (61980890084919934128000, 786432)))))
            (.split 185942670254759802384000
              (.split 111565602152855881430400
                (.split 92971335127379901192000
                  (.record (74377068101903920953600, 829440))
                  (.record (92971335127379901192000, 860160)))
                (.split 148754136203807841907200
                  (.record (111565602152855881430400, 884736))
                  (.record (148754136203807841907200, 921600))))
              (.split 278914005382139703576000
                (.split 223131204305711762860800
                  (.record (185942670254759802384000, 983040))
                  (.record (223131204305711762860800, 995328)))
                (.split 371885340509519604768000
                  (.record (278914005382139703576000, 1032192))
                  (.record (371885340509519604768000, 1105920))))))
          (.split 2454443247362829391468800
            (.split 1115656021528558814304000
              (.split 818147749120943130489600
                (.split 743770681019039209536000
                  (.record (557828010764279407152000, 1179648))
                  (.record (743770681019039209536000, 1228800)))
                (.split 985496152350226952635200
                  (.record (818147749120943130489600, 1244160))
                  (.record (985496152350226952635200, 1290240))))
              (.split 1636295498241886260979200
                (.split 1487541362038078419072000
                  (.record (1115656021528558814304000, 1327104))
                  (.record (1487541362038078419072000, 1351680)))
                (.split 1970992304700453905270400
                  (.record (1636295498241886260979200, 1382400))
                  (.record (1970992304700453905270400, 1474560)))))
            (.split 4927480761751134763176000
              (.split 3284987174500756508784000
                (.split 2956488457050680857905600
                  (.record (2454443247362829391468800, 1492992))
                  (.record (2956488457050680857905600, 1548288)))
                (.split 3941984609400907810540800
                  (.record (3284987174500756508784000, 1572864))
                  (.record (3941984609400907810540800, 1658880))))
              (.split 7883969218801815621081600
                (.split 5912976914101361715811200
                  (.record (4927480761751134763176000, 1720320))
                  (.record (5912976914101361715811200, 1769472)))
                (.split 9854961523502269526352000
                  (.record (7883969218801815621081600, 1843200))
                  (.split 11825953828202723431622400
                    (.record (9854961523502269526352000, 1966080))
                    (.record (11825953828202723431622400, 1990656))))))))
        (.split 563703799144329816907334400
          (.split 86723661406819971831897600
            (.split 43361830703409985915948800
              (.split 29564884570506808579056000
                (.split 19709923047004539052704000
                  (.record (14782442285253404289528000, 2064384))
                  (.record (19709923047004539052704000, 2211840)))
                (.split 39419846094009078105408000
                  (.record (29564884570506808579056000, 2359296))
                  (.record (39419846094009078105408000, 2457600))))
              (.split 59129769141013617158112000
                (.split 54202288379262482394936000
                  (.record (43361830703409985915948800, 2488320))
                  (.record (54202288379262482394936000, 2580480)))
                (.split 78839692188018156210816000
                  (.record (59129769141013617158112000, 2654208))
                  (.record (78839692188018156210816000, 2703360)))))
            (.split 193814243295544634018256000
              (.split 130085492110229957747846400
                (.split 108404576758524964789872000
                  (.record (86723661406819971831897600, 2764800))
                  (.record (108404576758524964789872000, 2949120)))
                (.split 162606865137787447184808000
                  (.record (130085492110229957747846400, 2985984))
                  (.record (162606865137787447184808000, 3096576))))
              (.split 290721364943316951027384000
                (.split 216809153517049929579744000
                  (.record (193814243295544634018256000, 3145728))
                  (.record (216809153517049929579744000, 3317760)))
                (.split 325213730275574894369616000
                  (.record (290721364943316951027384000, 3440640))
                  (.split 433618307034099859159488000
                    (.record (325213730275574894369616000, 3538944))
                    (.record (433618307034099859159488000, 3686400)))))))
          (.split 1744328189659901706164304000
            (.split 872164094829950853082152000
              (.split 650427460551149788739232000
                (.split 581442729886633902054768000
                  (.record (563703799144329816907334400, 3732480))
                  (.record (581442729886633902054768000, 3932160)))
                (.split 867236614068199718318976000
                  (.record (650427460551149788739232000, 3981312))
                  (.record (867236614068199718318976000, 4055040))))
              (.split 1162885459773267804109536000
                (.split 1084045767585249647898720000
                  (.record (872164094829950853082152000, 4128768))
                  (.record (1084045767585249647898720000, 4147200)))
                (.split 1691111397432989450722003200
                  (.record (1162885459773267804109536000, 4423680))
                  (.record (1691111397432989450722003200, 4478976)))))
            (.split 3488656379319803412328608000
              (.split 2558348011501189169040979200
                (.split 2325770919546535608219072000
                  (.record (1744328189659901706164304000, 4718592))
                  (.record (2325770919546535608219072000, 4915200)))
                (.split 3197935014376486461301224000
                  (.record (2558348011501189169040979200, 4976640))
                  (.record (3197935014376486461301224000, 5160960))))
              (.split 5116696023002378338081958400
                (.split 4651541839093071216438144000
                  (.record (3488656379319803412328608000, 5308416))
                  (.record (4651541839093071216438144000, 5406720)))
                (.split 6395870028752972922602448000
                  (.record (5116696023002378338081958400, 5529600))
                  (.split 7675044034503567507122937600
                    (.record (6395870028752972922602448000, 5898240))
                    (.record (7675044034503567507122937600, 5971968))))))))))

private def safe (pair : Pair) : Bool :=
  let bound := query pair.1 recordTree
  decide (bound.1 ≤ pair.1 ∧ pair.2 ≤ bound.2)

private theorem safe_bound {l : List Pair} {pair : Pair} (all : l.all safe = true)
    (member : pair ∈ l) : ∃ bound ∈ entries recordTree, bound.1 ≤ pair.1 ∧ pair.2 ≤ bound.2 := by
  refine ⟨query pair.1 recordTree, query_member pair.1 recordTree, ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp all pair member)

private def checkSuffix (number count : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => safe (number,count)
  | p :: tail, maximum, budget =>
    if maximum = 0 then safe (number,count)
    else (List.range (maximum+1)).all fun e =>
      if p^e ≤ budget then checkSuffix (number*p^e) (count*(e+1)) tail e (budget / p^e)
      else true

private theorem suffix_sound (ps : List ℕ) (maximum budget number count : ℕ) (pair : Pair)
    (checked : checkSuffix number count ps maximum budget = true)
    (member : pair ∈ candidates ps maximum budget) :
    safe (number*pair.1,count*pair.2) = true := by
  induction ps generalizing maximum budget number count pair with
  | nil =>
    change pair ∈ [(1,1)] at member
    obtain rfl := List.mem_singleton.mp member
    simpa [checkSuffix] using checked
  | cons p tail ih =>
    by_cases zero : maximum = 0
    · rw [candidates, if_pos zero] at member
      obtain rfl := List.mem_singleton.mp member
      simpa [checkSuffix,zero] using checked
    · rw [candidates, if_neg zero] at member
      rw [checkSuffix, if_neg zero] at checked
      obtain ⟨e, inRange, candidate⟩ := List.mem_flatMap.mp member
      have condition : p^e ≤ budget := by
        by_contra absent
        rw [if_neg absent] at candidate
        exact List.not_mem_nil candidate
      rw [if_pos condition] at candidate
      obtain ⟨⟨m,t⟩, smaller, rfl⟩ := List.mem_map.mp candidate
      have child := List.all_eq_true.mp checked e inRange
      rw [if_pos condition] at child
      simpa only [Nat.mul_assoc] using ih e (budget / p^e) (number*p^e) (count*(e+1)) (m,t) child smaller

private def checkBranch (a b : ℕ) : Bool :=
  let leading := 2^a*3^b
  checkSuffix leading ((a+1)*(b+1)) (primes.drop 2) b (endpoint / leading)

private theorem branch_sound {a b : ℕ} {pair : Pair}
    (checked : checkBranch a b = true) (member : pair ∈ branch a b) : safe pair = true := by
  let leading := 2^a*3^b
  change pair ∈ (candidates (primes.drop 2) b (endpoint/leading)).map
    (fun (x,c) => (leading*x,(a+1)*(b+1)*c)) at member
  obtain ⟨⟨m,t⟩, cast, rfl⟩ := List.mem_map.mp member
  exact suffix_sound _ _ _ _ _ (m,t) checked cast

private def certifyBlock (a lo hi : ℕ) : Bool :=
  (List.Ico lo hi).all (checkBranch a)

private theorem join_blocks {a lo mid hi : ℕ} (loMid : lo ≤ mid) (midHi : mid ≤ hi)
    (left : certifyBlock a lo mid = true) (right : certifyBlock a mid hi = true) :
    certifyBlock a lo hi = true := by
  unfold certifyBlock at *
  rw [← List.Ico.append_consecutive loMid midHi, List.all_append, left, right]
  rfl

private theorem use_block {a b : ℕ} (check : certifyBlock a 0 (a+1) = true) (bound : b ≤ a)
    {pair : Pair} (member : pair ∈ branch a b) :
    ∃ record ∈ entries recordTree, record.1 ≤ pair.1 ∧ pair.2 ≤ record.2 := by
  have branchOK := List.all_eq_true.mp check b (List.Ico.mem.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le bound⟩)
  have hit := branch_sound branchOK member
  exact safe_bound (l := [pair]) (by simpa using hit) (by simp)


set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_0_0 : certifyBlock 0 0 1 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_0 : certifyBlock 0 0 1 = true := check_0_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_1_0 : certifyBlock 1 0 2 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_1 : certifyBlock 1 0 2 = true := check_1_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_2_0 : certifyBlock 2 0 3 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_2 : certifyBlock 2 0 3 = true := check_2_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_3_0 : certifyBlock 3 0 4 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_3 : certifyBlock 3 0 4 = true := check_3_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_4_0 : certifyBlock 4 0 5 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_4 : certifyBlock 4 0 5 = true := check_4_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_5_0 : certifyBlock 5 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_5 : certifyBlock 5 0 6 = true := check_5_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_6_0 : certifyBlock 6 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_6_6 : certifyBlock 6 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_6 : certifyBlock 6 0 7 = true := (join_blocks (by decide) (by decide) check_6_0 check_6_6)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_7_0 : certifyBlock 7 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_7_6 : certifyBlock 7 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_7_7 : certifyBlock 7 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_7 : certifyBlock 7 0 8 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_7_0 check_7_6) check_7_7)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_8_0 : certifyBlock 8 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_8_6 : certifyBlock 8 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_8_7 : certifyBlock 8 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_8_8 : certifyBlock 8 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_8 : certifyBlock 8 0 9 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_8_0 check_8_6) check_8_7) check_8_8)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_9_0 : certifyBlock 9 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_9_6 : certifyBlock 9 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_9_7 : certifyBlock 9 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_9_8 : certifyBlock 9 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_9_9 : certifyBlock 9 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_9 : certifyBlock 9 0 10 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_9_0 check_9_6) check_9_7) check_9_8) check_9_9)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_10_0 : certifyBlock 10 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_10_6 : certifyBlock 10 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_10_7 : certifyBlock 10 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_10_8 : certifyBlock 10 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_10_9 : certifyBlock 10 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_10_10 : certifyBlock 10 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_10 : certifyBlock 10 0 11 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_10_0 check_10_6) check_10_7) check_10_8) check_10_9) check_10_10)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_11_0 : certifyBlock 11 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_11_6 : certifyBlock 11 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_11_7 : certifyBlock 11 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_11_8 : certifyBlock 11 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_11_9 : certifyBlock 11 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_11_10 : certifyBlock 11 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_11_11 : certifyBlock 11 11 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_11 : certifyBlock 11 0 12 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_11_0 check_11_6) check_11_7) check_11_8) check_11_9) check_11_10) check_11_11)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_12_0 : certifyBlock 12 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_12_6 : certifyBlock 12 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_12_7 : certifyBlock 12 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_12_8 : certifyBlock 12 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_12_9 : certifyBlock 12 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_12_10 : certifyBlock 12 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_12_11 : certifyBlock 12 11 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_12_12 : certifyBlock 12 12 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_12 : certifyBlock 12 0 13 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_12_0 check_12_6) check_12_7) check_12_8) check_12_9) check_12_10) check_12_11) check_12_12)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_0 : certifyBlock 13 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_6 : certifyBlock 13 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_7 : certifyBlock 13 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_8 : certifyBlock 13 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_9 : certifyBlock 13 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_10 : certifyBlock 13 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_11 : certifyBlock 13 11 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_12 : certifyBlock 13 12 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_13_13 : certifyBlock 13 13 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_13 : certifyBlock 13 0 14 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_13_0 check_13_6) check_13_7) check_13_8) check_13_9) check_13_10) check_13_11) check_13_12) check_13_13)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_0 : certifyBlock 14 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_6 : certifyBlock 14 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_7 : certifyBlock 14 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_8 : certifyBlock 14 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_9 : certifyBlock 14 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_10 : certifyBlock 14 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_11 : certifyBlock 14 11 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_12 : certifyBlock 14 12 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_13 : certifyBlock 14 13 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_14_14 : certifyBlock 14 14 15 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_14 : certifyBlock 14 0 15 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_14_0 check_14_6) check_14_7) check_14_8) check_14_9) check_14_10) check_14_11) check_14_12) check_14_13) check_14_14)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_0 : certifyBlock 15 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_6 : certifyBlock 15 6 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_7 : certifyBlock 15 7 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_8 : certifyBlock 15 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_9 : certifyBlock 15 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_10 : certifyBlock 15 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_11 : certifyBlock 15 11 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_12 : certifyBlock 15 12 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_13 : certifyBlock 15 13 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_15_14 : certifyBlock 15 14 16 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_15 : certifyBlock 15 0 16 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_15_0 check_15_6) check_15_7) check_15_8) check_15_9) check_15_10) check_15_11) check_15_12) check_15_13) check_15_14)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_0 : certifyBlock 16 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_6 : certifyBlock 16 6 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_8 : certifyBlock 16 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_9 : certifyBlock 16 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_10 : certifyBlock 16 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_11 : certifyBlock 16 11 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_12 : certifyBlock 16 12 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_13 : certifyBlock 16 13 15 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_16_15 : certifyBlock 16 15 17 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_16 : certifyBlock 16 0 17 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_16_0 check_16_6) check_16_8) check_16_9) check_16_10) check_16_11) check_16_12) check_16_13) check_16_15)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_0 : certifyBlock 17 0 6 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_6 : certifyBlock 17 6 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_8 : certifyBlock 17 8 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_9 : certifyBlock 17 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_10 : certifyBlock 17 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_11 : certifyBlock 17 11 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_12 : certifyBlock 17 12 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_14 : certifyBlock 17 14 16 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_17_16 : certifyBlock 17 16 18 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_17 : certifyBlock 17 0 18 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_17_0 check_17_6) check_17_8) check_17_9) check_17_10) check_17_11) check_17_12) check_17_14) check_17_16)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_18_0 : certifyBlock 18 0 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_18_7 : certifyBlock 18 7 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_18_9 : certifyBlock 18 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_18_10 : certifyBlock 18 10 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_18_11 : certifyBlock 18 11 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_18_13 : certifyBlock 18 13 15 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_18_15 : certifyBlock 18 15 18 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_18_18 : certifyBlock 18 18 19 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_18 : certifyBlock 18 0 19 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_18_0 check_18_7) check_18_9) check_18_10) check_18_11) check_18_13) check_18_15) check_18_18)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_19_0 : certifyBlock 19 0 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_19_7 : certifyBlock 19 7 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_19_9 : certifyBlock 19 9 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_19_10 : certifyBlock 19 10 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_19_12 : certifyBlock 19 12 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_19_14 : certifyBlock 19 14 17 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_19_17 : certifyBlock 19 17 20 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_19 : certifyBlock 19 0 20 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_19_0 check_19_7) check_19_9) check_19_10) check_19_12) check_19_14) check_19_17)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_20_0 : certifyBlock 20 0 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_20_7 : certifyBlock 20 7 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_20_9 : certifyBlock 20 9 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_20_11 : certifyBlock 20 11 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_20_13 : certifyBlock 20 13 15 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_20_15 : certifyBlock 20 15 18 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_20_18 : certifyBlock 20 18 21 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_20 : certifyBlock 20 0 21 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_20_0 check_20_7) check_20_9) check_20_11) check_20_13) check_20_15) check_20_18)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_21_0 : certifyBlock 21 0 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_21_7 : certifyBlock 21 7 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_21_9 : certifyBlock 21 9 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_21_11 : certifyBlock 21 11 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_21_13 : certifyBlock 21 13 16 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_21_16 : certifyBlock 21 16 21 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_21_21 : certifyBlock 21 21 22 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_21 : certifyBlock 21 0 22 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_21_0 check_21_7) check_21_9) check_21_11) check_21_13) check_21_16) check_21_21)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_22_0 : certifyBlock 22 0 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_22_7 : certifyBlock 22 7 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_22_9 : certifyBlock 22 9 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_22_11 : certifyBlock 22 11 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_22_13 : certifyBlock 22 13 16 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_22_16 : certifyBlock 22 16 22 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_22_22 : certifyBlock 22 22 23 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_22 : certifyBlock 22 0 23 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_22_0 check_22_7) check_22_9) check_22_11) check_22_13) check_22_16) check_22_22)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_23_0 : certifyBlock 23 0 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_23_7 : certifyBlock 23 7 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_23_9 : certifyBlock 23 9 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_23_11 : certifyBlock 23 11 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_23_14 : certifyBlock 23 14 18 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_23_18 : certifyBlock 23 18 24 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_23 : certifyBlock 23 0 24 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_23_0 check_23_7) check_23_9) check_23_11) check_23_14) check_23_18)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_24_0 : certifyBlock 24 0 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_24_7 : certifyBlock 24 7 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_24_9 : certifyBlock 24 9 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_24_11 : certifyBlock 24 11 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_24_14 : certifyBlock 24 14 19 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_24_19 : certifyBlock 24 19 25 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_24 : certifyBlock 24 0 25 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_24_0 check_24_7) check_24_9) check_24_11) check_24_14) check_24_19)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_25_0 : certifyBlock 25 0 7 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_25_7 : certifyBlock 25 7 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_25_10 : certifyBlock 25 10 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_25_13 : certifyBlock 25 13 18 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_25_18 : certifyBlock 25 18 26 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_25 : certifyBlock 25 0 26 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_25_0 check_25_7) check_25_10) check_25_13) check_25_18)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_26_0 : certifyBlock 26 0 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_26_8 : certifyBlock 26 8 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_26_11 : certifyBlock 26 11 15 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_26_15 : certifyBlock 26 15 25 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_26_25 : certifyBlock 26 25 27 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_26 : certifyBlock 26 0 27 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_26_0 check_26_8) check_26_11) check_26_15) check_26_25)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_27_0 : certifyBlock 27 0 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_27_8 : certifyBlock 27 8 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_27_11 : certifyBlock 27 11 15 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_27_15 : certifyBlock 27 15 28 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_27 : certifyBlock 27 0 28 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_27_0 check_27_8) check_27_11) check_27_15)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_28_0 : certifyBlock 28 0 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_28_8 : certifyBlock 28 8 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_28_11 : certifyBlock 28 11 16 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_28_16 : certifyBlock 28 16 29 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_28 : certifyBlock 28 0 29 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_28_0 check_28_8) check_28_11) check_28_16)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_29_0 : certifyBlock 29 0 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_29_8 : certifyBlock 29 8 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_29_12 : certifyBlock 29 12 19 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_29_19 : certifyBlock 29 19 30 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_29 : certifyBlock 29 0 30 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_29_0 check_29_8) check_29_12) check_29_19)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_30_0 : certifyBlock 30 0 8 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_30_8 : certifyBlock 30 8 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_30_12 : certifyBlock 30 12 21 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_30_21 : certifyBlock 30 21 31 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_30 : certifyBlock 30 0 31 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_30_0 check_30_8) check_30_12) check_30_21)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_31_0 : certifyBlock 31 0 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_31_9 : certifyBlock 31 9 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_31_14 : certifyBlock 31 14 32 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_31 : certifyBlock 31 0 32 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_31_0 check_31_9) check_31_14)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_32_0 : certifyBlock 32 0 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_32_9 : certifyBlock 32 9 15 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_32_15 : certifyBlock 32 15 33 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_32 : certifyBlock 32 0 33 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_32_0 check_32_9) check_32_15)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_33_0 : certifyBlock 33 0 9 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_33_9 : certifyBlock 33 9 16 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_33_16 : certifyBlock 33 16 34 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_33 : certifyBlock 33 0 34 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_33_0 check_33_9) check_33_16)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_34_0 : certifyBlock 34 0 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_34_10 : certifyBlock 34 10 22 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_34_22 : certifyBlock 34 22 35 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_34 : certifyBlock 34 0 35 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_34_0 check_34_10) check_34_22)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_35_0 : certifyBlock 35 0 10 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_35_10 : certifyBlock 35 10 34 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_35_34 : certifyBlock 35 34 36 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_35 : certifyBlock 35 0 36 = true := (join_blocks (by decide) (by decide) (join_blocks (by decide) (by decide) check_35_0 check_35_10) check_35_34)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_36_0 : certifyBlock 36 0 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_36_11 : certifyBlock 36 11 37 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_36 : certifyBlock 36 0 37 = true := (join_blocks (by decide) (by decide) check_36_0 check_36_11)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_37_0 : certifyBlock 37 0 11 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_37_11 : certifyBlock 37 11 38 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_37 : certifyBlock 37 0 38 = true := (join_blocks (by decide) (by decide) check_37_0 check_37_11)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_38_0 : certifyBlock 38 0 12 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_38_12 : certifyBlock 38 12 39 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_38 : certifyBlock 38 0 39 = true := (join_blocks (by decide) (by decide) check_38_0 check_38_12)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_39_0 : certifyBlock 39 0 13 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_39_13 : certifyBlock 39 13 40 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_39 : certifyBlock 39 0 40 = true := (join_blocks (by decide) (by decide) check_39_0 check_39_13)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_40_0 : certifyBlock 40 0 14 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_40_14 : certifyBlock 40 14 41 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_40 : certifyBlock 40 0 41 = true := (join_blocks (by decide) (by decide) check_40_0 check_40_14)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_41_0 : certifyBlock 41 0 16 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_41_16 : certifyBlock 41 16 42 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_41 : certifyBlock 41 0 42 = true := (join_blocks (by decide) (by decide) check_41_0 check_41_16)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_42_0 : certifyBlock 42 0 21 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_42_21 : certifyBlock 42 21 43 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_42 : certifyBlock 42 0 43 = true := (join_blocks (by decide) (by decide) check_42_0 check_42_21)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_43_0 : certifyBlock 43 0 44 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_43 : certifyBlock 43 0 44 = true := check_43_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_44_0 : certifyBlock 44 0 45 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_44 : certifyBlock 44 0 45 = true := check_44_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_45_0 : certifyBlock 45 0 46 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_45 : certifyBlock 45 0 46 = true := check_45_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_46_0 : certifyBlock 46 0 47 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_46 : certifyBlock 46 0 47 = true := check_46_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_47_0 : certifyBlock 47 0 48 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_47 : certifyBlock 47 0 48 = true := check_47_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_48_0 : certifyBlock 48 0 49 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_48 : certifyBlock 48 0 49 = true := check_48_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_49_0 : certifyBlock 49 0 50 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_49 : certifyBlock 49 0 50 = true := check_49_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_50_0 : certifyBlock 50 0 51 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_50 : certifyBlock 50 0 51 = true := check_50_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_51_0 : certifyBlock 51 0 52 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_51 : certifyBlock 51 0 52 = true := check_51_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_52_0 : certifyBlock 52 0 53 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_52 : certifyBlock 52 0 53 = true := check_52_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_53_0 : certifyBlock 53 0 54 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_53 : certifyBlock 53 0 54 = true := check_53_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_54_0 : certifyBlock 54 0 55 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_54 : certifyBlock 54 0 55 = true := check_54_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_55_0 : certifyBlock 55 0 56 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_55 : certifyBlock 55 0 56 = true := check_55_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_56_0 : certifyBlock 56 0 57 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_56 : certifyBlock 56 0 57 = true := check_56_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_57_0 : certifyBlock 57 0 58 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_57 : certifyBlock 57 0 58 = true := check_57_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_58_0 : certifyBlock 58 0 59 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_58 : certifyBlock 58 0 59 = true := check_58_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_59_0 : certifyBlock 59 0 60 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_59 : certifyBlock 59 0 60 = true := check_59_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_60_0 : certifyBlock 60 0 61 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_60 : certifyBlock 60 0 61 = true := check_60_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_61_0 : certifyBlock 61 0 62 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_61 : certifyBlock 61 0 62 = true := check_61_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_62_0 : certifyBlock 62 0 63 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_62 : certifyBlock 62 0 63 = true := check_62_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_63_0 : certifyBlock 63 0 64 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_63 : certifyBlock 63 0 64 = true := check_63_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_64_0 : certifyBlock 64 0 65 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_64 : certifyBlock 64 0 65 = true := check_64_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_65_0 : certifyBlock 65 0 66 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_65 : certifyBlock 65 0 66 = true := check_65_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_66_0 : certifyBlock 66 0 67 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_66 : certifyBlock 66 0 67 = true := check_66_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_67_0 : certifyBlock 67 0 68 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_67 : certifyBlock 67 0 68 = true := check_67_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_68_0 : certifyBlock 68 0 69 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_68 : certifyBlock 68 0 69 = true := check_68_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_69_0 : certifyBlock 69 0 70 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_69 : certifyBlock 69 0 70 = true := check_69_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_70_0 : certifyBlock 70 0 71 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_70 : certifyBlock 70 0 71 = true := check_70_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_71_0 : certifyBlock 71 0 72 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_71 : certifyBlock 71 0 72 = true := check_71_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_72_0 : certifyBlock 72 0 73 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_72 : certifyBlock 72 0 73 = true := check_72_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_73_0 : certifyBlock 73 0 74 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_73 : certifyBlock 73 0 74 = true := check_73_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_74_0 : certifyBlock 74 0 75 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_74 : certifyBlock 74 0 75 = true := check_74_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_75_0 : certifyBlock 75 0 76 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_75 : certifyBlock 75 0 76 = true := check_75_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_76_0 : certifyBlock 76 0 77 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_76 : certifyBlock 76 0 77 = true := check_76_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_77_0 : certifyBlock 77 0 78 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_77 : certifyBlock 77 0 78 = true := check_77_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_78_0 : certifyBlock 78 0 79 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_78 : certifyBlock 78 0 79 = true := check_78_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_79_0 : certifyBlock 79 0 80 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_79 : certifyBlock 79 0 80 = true := check_79_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_80_0 : certifyBlock 80 0 81 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_80 : certifyBlock 80 0 81 = true := check_80_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_81_0 : certifyBlock 81 0 82 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_81 : certifyBlock 81 0 82 = true := check_81_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_82_0 : certifyBlock 82 0 83 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_82 : certifyBlock 82 0 83 = true := check_82_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_83_0 : certifyBlock 83 0 84 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_83 : certifyBlock 83 0 84 = true := check_83_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_84_0 : certifyBlock 84 0 85 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_84 : certifyBlock 84 0 85 = true := check_84_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_85_0 : certifyBlock 85 0 86 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_85 : certifyBlock 85 0 86 = true := check_85_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_86_0 : certifyBlock 86 0 87 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_86 : certifyBlock 86 0 87 = true := check_86_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_87_0 : certifyBlock 87 0 88 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_87 : certifyBlock 87 0 88 = true := check_87_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_88_0 : certifyBlock 88 0 89 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_88 : certifyBlock 88 0 89 = true := check_88_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_89_0 : certifyBlock 89 0 90 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_89 : certifyBlock 89 0 90 = true := check_89_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_90_0 : certifyBlock 90 0 91 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_90 : certifyBlock 90 0 91 = true := check_90_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_91_0 : certifyBlock 91 0 92 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_91 : certifyBlock 91 0 92 = true := check_91_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem check_92_0 : certifyBlock 92 0 93 = true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_92 : certifyBlock 92 0 93 = true := check_92_0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 40000000 in
private theorem checked_all (a : ℕ) (bound : a ≤ 92) :
    certifyBlock a 0 (a+1) = true := by
  interval_cases a
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34
  · exact checked_35
  · exact checked_36
  · exact checked_37
  · exact checked_38
  · exact checked_39
  · exact checked_40
  · exact checked_41
  · exact checked_42
  · exact checked_43
  · exact checked_44
  · exact checked_45
  · exact checked_46
  · exact checked_47
  · exact checked_48
  · exact checked_49
  · exact checked_50
  · exact checked_51
  · exact checked_52
  · exact checked_53
  · exact checked_54
  · exact checked_55
  · exact checked_56
  · exact checked_57
  · exact checked_58
  · exact checked_59
  · exact checked_60
  · exact checked_61
  · exact checked_62
  · exact checked_63
  · exact checked_64
  · exact checked_65
  · exact checked_66
  · exact checked_67
  · exact checked_68
  · exact checked_69
  · exact checked_70
  · exact checked_71
  · exact checked_72
  · exact checked_73
  · exact checked_74
  · exact checked_75
  · exact checked_76
  · exact checked_77
  · exact checked_78
  · exact checked_79
  · exact checked_80
  · exact checked_81
  · exact checked_82
  · exact checked_83
  · exact checked_84
  · exact checked_85
  · exact checked_86
  · exact checked_87
  · exact checked_88
  · exact checked_89
  · exact checked_90
  · exact checked_91
  · exact checked_92

open OMA.S_oeis_a317518
private def totals (ps : List ℕ) (e : ℕ → ℕ) : Pair :=
  ((ps.map fun p => p^e p).prod, (ps.map fun p => e p+1).prod)

private def admissible : List ℕ → (ℕ → ℕ) → ℕ → Prop
  | [], _, _ => True
  | p :: tail, e, limit => 0 < p ∧ e p ≤ limit ∧ admissible tail e (e p)

private theorem exponent_order (ps : List ℕ) (e : ℕ → ℕ) (limit : ℕ)
    (sorted : ps.Pairwise (· < ·)) (positive : ∀ p ∈ ps, 0 < p)
    (small : ∀ p ∈ ps, e p ≤ limit)
    (order : ∀ p ∈ ps, ∀ q ∈ ps, p < q → e q ≤ e p) : admissible ps e limit := by
  induction ps generalizing limit with
  | nil => trivial
  | cons p tail ih =>
    obtain ⟨comparisons, tailSorted⟩ := List.pairwise_cons.mp sorted
    refine ⟨positive p (by simp), small p (by simp), ih (e p) tailSorted ?_ ?_ ?_⟩
    · exact fun q hq => positive q (by simp [hq])
    · exact fun q hq => order p (by simp) q (by simp [hq]) (comparisons q hq)
    · exact fun q hq r hr lt => order q (by simp [hq]) r (by simp [hr]) lt

private theorem totals_zero (ps : List ℕ) (e : ℕ → ℕ) (valid : admissible ps e 0) :
    totals ps e = (1,1) := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨_, le0, next⟩ := valid
    have zero : e p = 0 := Nat.eq_zero_of_le_zero le0
    have rest := ih (zero ▸ next)
    apply Prod.ext
    · change p^e p * (totals tail e).1 = 1
      simp [zero, rest]
    · change (e p+1) * (totals tail e).2 = 1
      simp [zero, rest]

private theorem candidate_complete (ps : List ℕ) (e : ℕ → ℕ) (limit budget : ℕ)
    (valid : admissible ps e limit) (fits : (totals ps e).1 ≤ budget) :
    totals ps e ∈ candidates ps limit budget := by
  induction ps generalizing limit budget with
  | nil => simp [totals, candidates]
  | cons p tail ih =>
    by_cases zero : limit = 0
    · subst limit
      rw [totals_zero _ _ valid, candidates, if_pos rfl]
      exact List.mem_singleton.mpr rfl
    obtain ⟨p0, eLim, next⟩ := valid
    have valueFits : p^e p * (totals tail e).1 ≤ budget := fits
    have tailPos : 0 < (totals tail e).1 := by
      have admitted (zs : List ℕ) (upper : ℕ) (h : admissible zs e upper) :
          ∀ q ∈ zs, 0 < q := by
        induction zs generalizing upper with
        | nil => simp
        | cons q rest step =>
          obtain ⟨q0,_,hrest⟩ := h
          intro r member
          rcases List.mem_cons.mp member with rfl | member
          · exact q0
          · exact step (e q) hrest r member
      change 0 < (tail.map fun q => q^e q).prod
      apply List.prod_pos
      intro t mem
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
      exact pow_pos (admitted tail (e p) next q hq) _
    have budgetPower : p^e p ≤ budget := (Nat.le_mul_of_pos_right _ tailPos).trans valueFits
    have tailFits : (totals tail e).1 ≤ budget / p^e p :=
      (Nat.le_div_iff_mul_le (pow_pos p0 _)).mpr (by simpa [mul_comm] using valueFits)
    rw [candidates, if_neg zero]
    apply List.mem_flatMap.mpr
    refine ⟨e p,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos budgetPower]
    exact List.mem_map.mpr ⟨totals tail e, ih _ _ next tailFits, rfl⟩

private theorem branch_complete (tail : List ℕ) (budget : ℕ) (e : ℕ → ℕ)
    (pattern : admissible tail e (e 3)) (fits : (totals (2::3::tail) e).1 ≤ budget) :
    totals (2::3::tail) e ∈ branchFor tail budget (e 2) (e 3) := by
  have fitsTail : (totals tail e).1 ≤ budget/(2^e 2*3^e 3) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have same : (totals tail e).1*(2^e 2*3^e 3) = (totals (2::3::tail) e).1 := by
      change (totals tail e).1*(2^e 2*3^e 3) = 2^e 2*(3^e 3*(totals tail e).1)
      ac_rfl
    rwa [same]
  rw [branchFor]
  refine List.mem_map.mpr ⟨totals tail e, candidate_complete _ e _ _ pattern fitsTail,?_⟩
  apply Prod.ext <;> simp only [totals, List.map_cons, List.prod_cons] <;> ac_rfl

private theorem card_power {p : ℕ} (prime : p.Prime) (a : ℕ) :
    (p^a).divisors.card = a+1 := by
  rw [Nat.divisors_prime_pow prime, Finset.card_map, Finset.card_range]

private theorem coprime_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun div => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp div))

private theorem card_pair {q p r : ℕ} (hq : q.Prime) (hp : p.Prime) (pq : p ≠ q)
    (copTwo : Nat.Coprime q r) (copP : p.Coprime r) (a b : ℕ) :
    (q^a*p^b*r).divisors.card = (a+1)*(b+1)*r.divisors.card := by
  have twoP : Nat.Coprime q p := coprime_primes hq hp pq.symm
  have pairR : (q^a*p^b).Coprime r := (copTwo.pow_left a).mul_left (copP.pow_left b)
  rw [pairR.card_divisors_mul, ((twoP.pow_left a).pow_right b).card_divisors_mul,
    card_power hq, card_power hp]

private theorem split_two_primes {n p q : ℕ} (pos : 0 < n) (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q) :
    ∃ r : ℕ, 0 < r ∧ r ∣ n ∧ Nat.Coprime q r ∧ p.Coprime r ∧
      n = q^(n.factorization q)*p^(n.factorization p)*r := by
  let m := ordCompl[p] n
  let r := ordCompl[q] m
  have mpos : 0 < m := Nat.ordCompl_pos p pos.ne'
  have rpos : 0 < r := Nat.ordCompl_pos q mpos.ne'
  have mdvd : m ∣ n := Nat.ordCompl_dvd n p
  have rdvd : r ∣ m := Nat.ordCompl_dvd m q
  have copTwo : Nat.Coprime q r := Nat.coprime_ordCompl hq mpos.ne'
  have copP : p.Coprime r := (Nat.coprime_ordCompl hp pos.ne').coprime_dvd_right rdvd
  have expTwo : m.factorization q = n.factorization q := by
    simp [m, Nat.factorization_ordCompl, Finsupp.erase_ne, Ne.symm pq]
  have first : p^(n.factorization p) * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have second : q^(m.factorization q) * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
  refine ⟨r,rpos,rdvd.trans mdvd,copTwo,copP,?_⟩
  rw [expTwo] at second
  calc
    n = p^(n.factorization p)*m := first.symm
    _ = p^(n.factorization p)*(q^(n.factorization q)*r) := by rw [second]
    _ = _ := by ring

private theorem can_swap {n q p : ℕ} (hc : HighlyComposite n) (hq : q.Prime) (hp : p.Prime) (qp : q < p) :
    n.factorization p ≤ n.factorization q := by
  obtain ⟨r,rpos,_,ct,cp,shape⟩ := split_two_primes hc.1 hp hq (Ne.symm (ne_of_lt qp))
  have qpos := hq.pos
  have ppos := hp.pos
  let a := n.factorization q
  let b := n.factorization p
  change n = q^a*p^b*r at shape
  change b ≤ a
  by_contra! greater
  have positive : 0 < b-a := by omega
  have power : q^(b-a) < p^(b-a) := Nat.pow_lt_pow_left qp (by omega)
  let m := q^b*p^a*r
  have mpos : 0 < m := by dsimp [m]; positivity
  have bDecomp : b = a + (b-a) := by omega
  have smaller : m < n := by
    rw [shape]
    calc
      m = (q^a*p^a*r)*q^(b-a) := by
        dsimp [m]
        rw [show q^b = q^a*q^(b-a) by rw [← pow_add, ← bDecomp]]
        ring
      _ < (q^a*p^a*r)*p^(b-a) := Nat.mul_lt_mul_of_pos_left power (by positivity)
      _ = _ := by
        rw [show p^b = p^a*p^(b-a) by rw [← pow_add, ← bDecomp]]
        ring
  have count := hc.2 m mpos smaller
  have same : m.divisors.card = n.divisors.card := by
    rw [show m.divisors.card = (b+1)*(a+1)*r.divisors.card from card_pair hq hp (Ne.symm (ne_of_lt qp)) ct cp b a]
    have old : n.divisors.card = (a+1)*(b+1)*r.divisors.card := calc
      _ = (q^a*p^b*r).divisors.card := congrArg (fun x : ℕ => x.divisors.card) shape
      _ = _ := card_pair hq hp (Ne.symm (ne_of_lt qp)) ct cp a b
    rw [old, mul_comm (b+1) (a+1)]
  exact (Nat.ne_of_lt count) same


open Finset OMA.S_oeis_a317518

private theorem listed_primes : ∀ p ∈ primes, Nat.Prime p := by decide +kernel

private theorem sorted_primes : primes.Pairwise (· < ·) := by decide +kernel

private theorem primorial_dvd_of_primes {n : ℕ} (ps : List ℕ)
    (distinct : ps.Nodup) (prime : ∀ p ∈ ps, Nat.Prime p) (dvd : ∀ p ∈ ps, p ∣ n) :
    ps.prod ∣ n := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp distinct
    have cop : Nat.Coprime p tail.prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      exact coprime_primes (prime p (by simp)) (prime q (by simp [hq]))
        (fun eq => absent (eq ▸ hq))
    exact cop.mul_dvd_of_dvd_of_dvd (dvd p (by simp))
      (ih rest (fun q hq => prime q (by simp [hq])) (fun q hq => dvd q (by simp [hq])))

private theorem supported {n : ℕ} (hc : HighlyComposite n) (fits : n ≤ endpoint) :
    n.primeFactors ⊆ primes.toFinset := by
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  suffices small : p < 73 by
    have cover : ∀ r : Fin 73, Nat.Prime r.val → r.val ∈ primes := by decide +kernel
    exact List.mem_toFinset.mpr (cover ⟨p, small⟩ prime)
  by_contra! large
  let ps := primes ++ [73]
  have distinct : ps.Nodup := by decide +kernel
  have allPrime : ∀ q ∈ ps, Nat.Prime q := by decide +kernel
  have allSmall : ∀ q ∈ ps, q ≤ 73 := by decide +kernel
  have hpDvd := Nat.dvd_of_mem_primeFactors hp
  have pPos : 0 < n.factorization p :=
    (prime.factorization_pos_of_dvd hc.1.ne' hpDvd)
  have divisors : ∀ q ∈ ps, q ∣ n := by
    intro q hq
    rcases lt_or_eq_of_le ((allSmall q hq).trans large) with lt | rfl
    · have qPos := pPos.trans_le (can_swap hc (allPrime q hq) prime lt)
      exact by_contra (fun hn => (Nat.ne_of_gt qPos) (Nat.factorization_eq_zero_of_not_dvd hn))
    · exact hpDvd
  have bound := (Nat.le_of_dvd hc.1 (primorial_dvd_of_primes ps distinct allPrime divisors)).trans fits
  exact (show ¬ ps.prod ≤ endpoint by decide +kernel) bound

private theorem all_exponents_le {n : ℕ} (hc : HighlyComposite n) (fits : n ≤ endpoint) :
    ∀ p ∈ primes, n.factorization p ≤ 92 := by
  intro p hp
  have prime := listed_primes p hp
  by_contra! many
  have power : p^93 ∣ n :=
    (prime.pow_dvd_iff_le_factorization hc.1.ne').mpr (by omega)
  have small := (Nat.le_of_dvd hc.1 power).trans fits
  have ge := Nat.pow_le_pow_left prime.two_le 93
  exact (show ¬ (2 : ℕ)^93 ≤ endpoint by decide +kernel) (ge.trans small)

private theorem pair_is_totals {n : ℕ} (hc : HighlyComposite n) (fits : n ≤ endpoint) :
    (n,n.divisors.card) = totals primes n.factorization := by
  have cover := supported hc fits
  have nodup : primes.Nodup := by decide +kernel
  have extend (f : ℕ → ℕ) (one : ∀ p ∉ n.primeFactors, f p = 1) :
      ∏ p ∈ n.primeFactors, f p = (primes.map f).prod := by
    exact (Finset.prod_subset cover (fun p _ absent => one p absent)).trans (List.prod_toFinset f nodup)
  have zero (p : ℕ) (absent : p ∉ n.primeFactors) : n.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp absent
  apply Prod.ext
  · change n = (primes.map fun p => p^n.factorization p).prod
    rw [← extend _ (fun p hp => by rw [zero p hp, pow_zero]),
      ← Nat.prod_factorization_eq_prod_primeFactors (· ^ ·)]
    exact (Nat.prod_factorization_pow_eq_self hc.1.ne').symm
  · change n.divisors.card = (primes.map fun p => n.factorization p+1).prod
    rw [← extend _ (fun p hp => by rw [zero p hp]),
      Nat.card_divisors hc.1.ne']

private theorem record_in_branch {n : ℕ} (hc : HighlyComposite n) (fits : n ≤ endpoint) :
    n.factorization 2 ≤ 92 ∧ n.factorization 3 ≤ n.factorization 2 ∧
    (n,n.divisors.card) ∈ branch (n.factorization 2) (n.factorization 3) := by
  have ordered (p : ℕ) (hp : p ∈ primes) (q : ℕ) (hq : q ∈ primes) (lt : p < q) :=
    can_swap hc (listed_primes p hp) (listed_primes q hq) lt
  have limits := all_exponents_le hc fits
  have admitted := exponent_order primes n.factorization 92 sorted_primes
    (fun p hp => (listed_primes p hp).pos) limits ordered
  have key := pair_is_totals hc fits
  refine ⟨limits 2 (by decide +kernel), ordered 2 (by decide +kernel) 3 (by decide +kernel) (by decide),?_⟩
  rw [key]
  exact branch_complete (primes.drop 2) endpoint n.factorization admitted.2.2.2.2
    (show (totals primes n.factorization).1 ≤ endpoint by rw [← key]; exact fits)


private theorem divisor_count_of_totals (ps : List ℕ) (e : ℕ → ℕ)
    (distinct : ps.Nodup) (prime : ∀ p ∈ ps, Nat.Prime p) :
    ((totals ps e).1).divisors.card = (totals ps e).2 := by
  induction ps with
  | nil => simp [totals]
  | cons p tail ih =>
    obtain ⟨absent, other⟩ := List.nodup_cons.mp distinct
    have hp := prime p (by simp)
    have ht : ∀ q ∈ tail, Nat.Prime q := fun q hq => prime q (by simp [hq])
    have cop : (p^e p).Coprime (totals tail e).1 := by
      change (p^e p).Coprime (tail.map fun q => q^e q).prod
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact ((coprime_primes hp (ht r hr) (fun eq => absent (eq ▸ hr))).pow_left _).pow_right _
    change (p^e p*(totals tail e).1).divisors.card = (e p+1)*(totals tail e).2
    rw [cop.card_divisors_mul, card_power hp, ih other ht]

private def recordData : List (Pair × List ℕ) := 
  [((1,1),[]),
  ((2,2),[1]),
  ((4,3),[2]),
  ((6,4),[1, 1]),
  ((12,6),[2, 1]),
  ((24,8),[3, 1]),
  ((36,9),[2, 2]),
  ((48,10),[4, 1]),
  ((60,12),[2, 1, 1]),
  ((120,16),[3, 1, 1]),
  ((180,18),[2, 2, 1]),
  ((240,20),[4, 1, 1]),
  ((360,24),[3, 2, 1]),
  ((720,30),[4, 2, 1]),
  ((840,32),[3, 1, 1, 1]),
  ((1260,36),[2, 2, 1, 1]),
  ((1680,40),[4, 1, 1, 1]),
  ((2520,48),[3, 2, 1, 1]),
  ((5040,60),[4, 2, 1, 1]),
  ((7560,64),[3, 3, 1, 1]),
  ((10080,72),[5, 2, 1, 1]),
  ((15120,80),[4, 3, 1, 1]),
  ((20160,84),[6, 2, 1, 1]),
  ((25200,90),[4, 2, 2, 1]),
  ((27720,96),[3, 2, 1, 1, 1]),
  ((45360,100),[4, 4, 1, 1]),
  ((50400,108),[5, 2, 2, 1]),
  ((55440,120),[4, 2, 1, 1, 1]),
  ((83160,128),[3, 3, 1, 1, 1]),
  ((110880,144),[5, 2, 1, 1, 1]),
  ((166320,160),[4, 3, 1, 1, 1]),
  ((221760,168),[6, 2, 1, 1, 1]),
  ((277200,180),[4, 2, 2, 1, 1]),
  ((332640,192),[5, 3, 1, 1, 1]),
  ((498960,200),[4, 4, 1, 1, 1]),
  ((554400,216),[5, 2, 2, 1, 1]),
  ((665280,224),[6, 3, 1, 1, 1]),
  ((720720,240),[4, 2, 1, 1, 1, 1]),
  ((1081080,256),[3, 3, 1, 1, 1, 1]),
  ((1441440,288),[5, 2, 1, 1, 1, 1]),
  ((2162160,320),[4, 3, 1, 1, 1, 1]),
  ((2882880,336),[6, 2, 1, 1, 1, 1]),
  ((3603600,360),[4, 2, 2, 1, 1, 1]),
  ((4324320,384),[5, 3, 1, 1, 1, 1]),
  ((6486480,400),[4, 4, 1, 1, 1, 1]),
  ((7207200,432),[5, 2, 2, 1, 1, 1]),
  ((8648640,448),[6, 3, 1, 1, 1, 1]),
  ((10810800,480),[4, 3, 2, 1, 1, 1]),
  ((14414400,504),[6, 2, 2, 1, 1, 1]),
  ((17297280,512),[7, 3, 1, 1, 1, 1]),
  ((21621600,576),[5, 3, 2, 1, 1, 1]),
  ((32432400,600),[4, 4, 2, 1, 1, 1]),
  ((36756720,640),[4, 3, 1, 1, 1, 1, 1]),
  ((43243200,672),[6, 3, 2, 1, 1, 1]),
  ((61261200,720),[4, 2, 2, 1, 1, 1, 1]),
  ((73513440,768),[5, 3, 1, 1, 1, 1, 1]),
  ((110270160,800),[4, 4, 1, 1, 1, 1, 1]),
  ((122522400,864),[5, 2, 2, 1, 1, 1, 1]),
  ((147026880,896),[6, 3, 1, 1, 1, 1, 1]),
  ((183783600,960),[4, 3, 2, 1, 1, 1, 1]),
  ((245044800,1008),[6, 2, 2, 1, 1, 1, 1]),
  ((294053760,1024),[7, 3, 1, 1, 1, 1, 1]),
  ((367567200,1152),[5, 3, 2, 1, 1, 1, 1]),
  ((551350800,1200),[4, 4, 2, 1, 1, 1, 1]),
  ((698377680,1280),[4, 3, 1, 1, 1, 1, 1, 1]),
  ((735134400,1344),[6, 3, 2, 1, 1, 1, 1]),
  ((1102701600,1440),[5, 4, 2, 1, 1, 1, 1]),
  ((1396755360,1536),[5, 3, 1, 1, 1, 1, 1, 1]),
  ((2095133040,1600),[4, 4, 1, 1, 1, 1, 1, 1]),
  ((2205403200,1680),[6, 4, 2, 1, 1, 1, 1]),
  ((2327925600,1728),[5, 2, 2, 1, 1, 1, 1, 1]),
  ((2793510720,1792),[6, 3, 1, 1, 1, 1, 1, 1]),
  ((3491888400,1920),[4, 3, 2, 1, 1, 1, 1, 1]),
  ((4655851200,2016),[6, 2, 2, 1, 1, 1, 1, 1]),
  ((5587021440,2048),[7, 3, 1, 1, 1, 1, 1, 1]),
  ((6983776800,2304),[5, 3, 2, 1, 1, 1, 1, 1]),
  ((10475665200,2400),[4, 4, 2, 1, 1, 1, 1, 1]),
  ((13967553600,2688),[6, 3, 2, 1, 1, 1, 1, 1]),
  ((20951330400,2880),[5, 4, 2, 1, 1, 1, 1, 1]),
  ((27935107200,3072),[7, 3, 2, 1, 1, 1, 1, 1]),
  ((41902660800,3360),[6, 4, 2, 1, 1, 1, 1, 1]),
  ((48886437600,3456),[5, 3, 2, 2, 1, 1, 1, 1]),
  ((64250746560,3584),[6, 3, 1, 1, 1, 1, 1, 1, 1]),
  ((73329656400,3600),[4, 4, 2, 2, 1, 1, 1, 1]),
  ((80313433200,3840),[4, 3, 2, 1, 1, 1, 1, 1, 1]),
  ((97772875200,4032),[6, 3, 2, 2, 1, 1, 1, 1]),
  ((128501493120,4096),[7, 3, 1, 1, 1, 1, 1, 1, 1]),
  ((146659312800,4320),[5, 4, 2, 2, 1, 1, 1, 1]),
  ((160626866400,4608),[5, 3, 2, 1, 1, 1, 1, 1, 1]),
  ((240940299600,4800),[4, 4, 2, 1, 1, 1, 1, 1, 1]),
  ((293318625600,5040),[6, 4, 2, 2, 1, 1, 1, 1]),
  ((321253732800,5376),[6, 3, 2, 1, 1, 1, 1, 1, 1]),
  ((481880599200,5760),[5, 4, 2, 1, 1, 1, 1, 1, 1]),
  ((642507465600,6144),[7, 3, 2, 1, 1, 1, 1, 1, 1]),
  ((963761198400,6720),[6, 4, 2, 1, 1, 1, 1, 1, 1]),
  ((1124388064800,6912),[5, 3, 2, 2, 1, 1, 1, 1, 1]),
  ((1606268664000,7168),[6, 3, 3, 1, 1, 1, 1, 1, 1]),
  ((1686582097200,7200),[4, 4, 2, 2, 1, 1, 1, 1, 1]),
  ((1927522396800,7680),[7, 4, 2, 1, 1, 1, 1, 1, 1]),
  ((2248776129600,8064),[6, 3, 2, 2, 1, 1, 1, 1, 1]),
  ((3212537328000,8192),[7, 3, 3, 1, 1, 1, 1, 1, 1]),
  ((3373164194400,8640),[5, 4, 2, 2, 1, 1, 1, 1, 1]),
  ((4497552259200,9216),[7, 3, 2, 2, 1, 1, 1, 1, 1]),
  ((6746328388800,10080),[6, 4, 2, 2, 1, 1, 1, 1, 1]),
  ((8995104518400,10368),[8, 3, 2, 2, 1, 1, 1, 1, 1]),
  ((9316358251200,10752),[6, 3, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((13492656777600,11520),[7, 4, 2, 2, 1, 1, 1, 1, 1]),
  ((18632716502400,12288),[7, 3, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((26985313555200,12960),[8, 4, 2, 2, 1, 1, 1, 1, 1]),
  ((27949074753600,13440),[6, 4, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((32607253879200,13824),[5, 3, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((46581791256000,14336),[6, 3, 3, 1, 1, 1, 1, 1, 1, 1]),
  ((48910880818800,14400),[4, 4, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((55898149507200,15360),[7, 4, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((65214507758400,16128),[6, 3, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((93163582512000,16384),[7, 3, 3, 1, 1, 1, 1, 1, 1, 1]),
  ((97821761637600,17280),[5, 4, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((130429015516800,18432),[7, 3, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((195643523275200,20160),[6, 4, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((260858031033600,20736),[8, 3, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((288807105787200,21504),[6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((391287046550400,23040),[7, 4, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((577614211574400,24576),[7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((782574093100800,25920),[8, 4, 2, 2, 1, 1, 1, 1, 1, 1]),
  ((866421317361600,26880),[6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1010824870255200,27648),[5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((1444035528936000,28672),[6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1516237305382800,28800),[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((1732842634723200,30720),[7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((2021649740510400,32256),[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((2888071057872000,32768),[7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((3032474610765600,34560),[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((4043299481020800,36864),[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((6064949221531200,40320),[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((8086598962041600,41472),[8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((10108248702552000,43008),[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((12129898443062400,46080),[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((18194847664593600,48384),[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((20216497405104000,49152),[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((24259796886124800,51840),[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((30324746107656000,53760),[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((36389695329187200,55296),[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((48519593772249600,57600),[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((60649492215312000,61440),[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((72779390658374400,62208),[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ((74801040398884800,64512),[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((106858629141264000,65536),[7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((112201560598327200,69120),[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((149602080797769600,73728),[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((224403121196654400,80640),[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((299204161595539200,82944),[8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((374005201994424000,86016),[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((448806242393308800,92160),[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((673209363589963200,96768),[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((748010403988848000,98304),[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((897612484786617600,103680),[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1122015605983272000,107520),[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1346418727179926400,110592),[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1795224969573235200,115200),[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((2244031211966544000,122880),[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((2692837454359852800,124416),[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((3066842656354276800,129024),[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((4381203794791824000,131072),[7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((4488062423933088000,138240),[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((6133685312708553600,147456),[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((8976124847866176000,153600),[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((9200527969062830400,161280),[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((12267370625417107200,165888),[8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((15334213281771384000,172032),[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((18401055938125660800,184320),[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((27601583907188491200,193536),[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((30668426563542768000,196608),[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((36802111876251321600,207360),[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((46002639845314152000,215040),[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((55203167814376982400,221184),[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((73604223752502643200,230400),[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((92005279690628304000,245760),[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((110406335628753964800,248832),[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((131874234223233902400,258048),[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((184010559381256608000,276480),[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((263748468446467804800,294912),[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((368021118762513216000,307200),[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((395622702669701707200,322560),[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((527496936892935609600,331776),[8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((659371171116169512000,344064),[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((791245405339403414400,368640),[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1186868108009105121600,387072),[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1318742342232339024000,393216),[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1582490810678806828800,414720),[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1978113513348508536000,430080),[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((2373736216018210243200,442368),[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((3164981621357613657600,460800),[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((3956227026697017072000,491520),[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((4747472432036420486400,497664),[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((5934340540045525608000,516096),[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((7912454053394034144000,552960),[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((11868681080091051216000,589824),[7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((15824908106788068288000,614400),[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((17407398917466875116800,622080),[8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((18594267025475980238400,645120),[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((23737362160182102432000,663552),[8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((30990445042459967064000,688128),[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((34814797834933750233600,691200),[9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((37188534050951960476800,737280),[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((52222196752400625350400,746496),[8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((55782801076427940715200,774144),[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((61980890084919934128000,786432),[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((74377068101903920953600,829440),[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((92971335127379901192000,860160),[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((111565602152855881430400,884736),[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((148754136203807841907200,921600),[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((185942670254759802384000,983040),[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((223131204305711762860800,995328),[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((278914005382139703576000,1032192),[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((371885340509519604768000,1105920),[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((557828010764279407152000,1179648),[7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((743770681019039209536000,1228800),[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((818147749120943130489600,1244160),[8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((985496152350226952635200,1290240),[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1115656021528558814304000,1327104),[8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1487541362038078419072000,1351680),[10, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1636295498241886260979200,1382400),[9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1970992304700453905270400,1474560),[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((2454443247362829391468800,1492992),[8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((2956488457050680857905600,1548288),[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((3284987174500756508784000,1572864),[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((3941984609400907810540800,1658880),[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((4927480761751134763176000,1720320),[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((5912976914101361715811200,1769472),[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((7883969218801815621081600,1843200),[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((9854961523502269526352000,1966080),[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((11825953828202723431622400,1990656),[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((14782442285253404289528000,2064384),[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((19709923047004539052704000,2211840),[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((29564884570506808579056000,2359296),[7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((39419846094009078105408000,2457600),[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((43361830703409985915948800,2488320),[8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((54202288379262482394936000,2580480),[6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((59129769141013617158112000,2654208),[8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((78839692188018156210816000,2703360),[10, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((86723661406819971831897600,2764800),[9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((108404576758524964789872000,2949120),[7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((130085492110229957747846400,2985984),[8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((162606865137787447184808000,3096576),[6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((193814243295544634018256000,3145728),[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((216809153517049929579744000,3317760),[8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((290721364943316951027384000,3440640),[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((325213730275574894369616000,3538944),[7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((433618307034099859159488000,3686400),[9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((563703799144329816907334400,3732480),[8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((581442729886633902054768000,3932160),[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((650427460551149788739232000,3981312),[8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((867236614068199718318976000,4055040),[10, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((872164094829950853082152000,4128768),[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1084045767585249647898720000,4147200),[8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1162885459773267804109536000,4423680),[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1691111397432989450722003200,4478976),[8, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((1744328189659901706164304000,4718592),[7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((2325770919546535608219072000,4915200),[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((2558348011501189169040979200,4976640),[8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((3197935014376486461301224000,5160960),[6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((3488656379319803412328608000,5308416),[8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((4651541839093071216438144000,5406720),[10, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((5116696023002378338081958400,5529600),[9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((6395870028752972922602448000,5898240),[7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ((7675044034503567507122937600,5971968),[8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])]

private def indexedExponent (es : List ℕ) (p : ℕ) : ℕ :=
  es[primes.idxOf p]?.getD 0

private def recordValues (row : Pair × List ℕ) : Bool :=
  decide (0 < row.1.1 ∧ row.1.1 ≤ endpoint ∧ totals primes (indexedExponent row.2) = row.1)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 10000000 in
private theorem table_values : recordData.all recordValues = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem table_match : recordData.map Prod.fst = entries recordTree := by decide +kernel

private theorem record_facts {row : Pair} (hit : row ∈ entries recordTree) :
    0 < row.1 ∧ row.1 ≤ endpoint ∧ row.1.divisors.card = row.2 := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (table_match ▸ hit)
  have checks : 0 < v.1.1 ∧ v.1.1 ≤ endpoint ∧ totals primes (indexedExponent v.2) = v.1 :=
    of_decide_eq_true (List.all_eq_true.mp table_values v hv)
  obtain ⟨pos, bounded, correct⟩ := checks
  have value := divisor_count_of_totals primes (indexedExponent v.2) (by decide +kernel) listed_primes
  rw [correct] at value
  exact ⟨pos,bounded,value⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 10000000 in
private theorem table_order :
    (entries recordTree).Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) := by decide +kernel

private theorem records_increase {u v : Pair} (hu : u ∈ entries recordTree) (hv : v ∈ entries recordTree)
    (lt : u.1 < v.1) : u.2 < v.2 := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hv
  rcases lt_trichotomy i j with h | rfl | h
  · exact (table_order.rel_get_of_lt (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) h).2
  ·
    exact (Nat.lt_irrefl _ lt).elim
  · exact (Nat.lt_asymm lt (table_order.rel_get_of_lt (a := ⟨j,hj⟩) (b := ⟨i,hi⟩) h).1).elim

private theorem contains_highly_composite {n : ℕ} (hc : HighlyComposite n) (bounded : n ≤ endpoint) :
    (n,n.divisors.card) ∈ entries recordTree := by
  obtain ⟨a, b, member⟩ := record_in_branch hc bounded
  obtain ⟨r, hr, small, many⟩ := use_block (checked_all (n.factorization 2) a) b member
  have facts := record_facts hr
  have same : r.1 = n := by
    by_contra! different
    have strict := hc.2 r.1 facts.1 (lt_of_le_of_ne small different)
    rw [facts.2.2] at strict
    exact (Nat.not_le_of_lt strict) many
  have count : r.2 = n.divisors.card := by rw [← facts.2.2,same]
  have eq : r = (n,n.divisors.card) := Prod.ext same count
  exact eq ▸ hr

private theorem least_same_count {n : ℕ} (pos : 0 < n) :
    ∃ m : ℕ, HighlyComposite m ∧ m ≤ n ∧ n.divisors.card ≤ m.divisors.card := by
  classical
  have witness : ∃ m : ℕ, 0 < m ∧ n.divisors.card ≤ m.divisors.card :=
    ⟨n,pos,le_rfl⟩
  obtain ⟨mp,mc⟩ := Nat.find_spec witness
  refine ⟨Nat.find witness, ⟨mp,?_⟩,Nat.find_min' witness ⟨pos,le_rfl⟩,mc⟩
  intro k kp kl
  exact (not_le.mp (fun cb => Nat.find_min witness kl ⟨kp,cb⟩)).trans_le mc

private theorem every_record_highly_composite {r : Pair} (hr : r ∈ entries recordTree) :
    HighlyComposite r.1 := by
  have ⟨positive, fits, count⟩ := record_facts hr
  refine ⟨positive, fun n pos small => ?_⟩
  obtain ⟨m,hm,mn,many⟩ := least_same_count pos
  have before := mn.trans_lt small
  have inside := contains_highly_composite hm (before.le.trans fits)
  exact many.trans_lt (count ▸ records_increase inside hr before)

private theorem checked_ceiling (n : ℕ) (pos : 0 < n) :
    ⌈Real.sqrt (n : ℝ)⌉₊ = (n-1).sqrt+1 := by
  have low := Nat.sqrt_le' (n-1)
  have high := Nat.lt_succ_sqrt' (n-1)
  have lt : (n-1).sqrt^2 < n := by omega
  have le : n ≤ ((n-1).sqrt+1)^2 := by
    simpa [Nat.succ_eq_add_one] using (show n ≤ (n-1).sqrt.succ^2 by omega)
  apply (Nat.ceil_eq_iff (by positivity)).mpr
  constructor
  · simp only [Nat.add_sub_cancel]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ((n-1).sqrt : ℝ))]
    exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast lt)
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast le⟩

private def squareGap (row : Pair) : Bool :=
  let d := ((row.1-1).sqrt+1)^2 - row.1
  decide (d.sqrt^2 = d)

private theorem squareGap_iff {n count : ℕ} (positive : 0 < n) :
    squareGap (n,count) = true ↔ ∃ d : ℕ, ⌈Real.sqrt (n : ℝ)⌉₊^2 = n+d^2 := by
  rw [checked_ceiling n positive]
  let upper := (n-1).sqrt+1
  let gap := upper^2-n
  have sh : n-1 < upper^2 := by
    simpa [upper, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n-1)
  have fits : n ≤ upper^2 := by omega
  change decide (gap.sqrt^2 = gap) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro checked
    exact ⟨gap.sqrt, by rw [checked]; exact (Nat.add_sub_of_le fits).symm⟩
  · rintro ⟨d,hd⟩
    change upper^2 = n+d^2 at hd
    have eq : gap = d^2 := by dsimp [gap]; omega
    rw [eq, Nat.sqrt_eq']

private def included : Finset ℕ :=
  ((entries recordTree).filter squareGap |>.map Prod.fst).toFinset

set_option maxRecDepth 8000 in
private theorem included_count : included.card = 120 := by decide +kernel

theorem prefix_count : (terms ∩ Set.Iic endpoint).ncard = 120 := by
  have eq : terms ∩ Set.Iic endpoint = (included : Set ℕ) := by
    ext n
    constructor
    · rintro ⟨⟨hc, gap⟩,fits⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨(n,n.divisors.card),List.mem_filter.mpr
          ⟨contains_highly_composite hc fits,(squareGap_iff hc.1).mpr gap⟩,rfl⟩)
    · intro member
      obtain ⟨r, h, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
      obtain ⟨hr,square⟩ := List.mem_filter.mp h
      have facts := record_facts hr
      exact ⟨⟨every_record_highly_composite hr,(squareGap_iff facts.1).mp square⟩,facts.2.1⟩
  rw [eq, Set.ncard_coe_finset, included_count]


end CompositeRecordSearch

namespace OMA.R_oeis_a317518_R1_H1_R1

open OMA.S_oeis_a317518

/-- Exclude later terms whose square gap has even square root, including zero. -/
def H1 : Prop := ∀ n d : ℕ, 7675044034503567507122937600 < n → HighlyComposite n →
  ⌈Real.sqrt (n : ℝ)⌉₊^2 ≠ n + (2*d)^2

/-- Exclude later terms whose square gap has odd square root. -/
def H2 : Prop := ∀ n d : ℕ, 7675044034503567507122937600 < n → HighlyComposite n →
  ⌈Real.sqrt (n : ℝ)⌉₊^2 ≠ n + (2*d+1)^2

theorem main : H1 → H2 → OMA.R_oeis_a317518_R1.H1 := by
  intro evenGap oddGap
  have eq : terms = terms ∩ Set.Iic 7675044034503567507122937600 := by
    ext n
    constructor
    · intro h
      refine ⟨h, ?_⟩
      change n ≤ 7675044034503567507122937600
      by_contra! beyond
      obtain ⟨hc, d, gap⟩ := h
      by_cases parity : Even d
      · obtain ⟨k, parts⟩ := parity
        rw [show d = 2*k by omega] at gap
        exact evenGap n k beyond hc gap
      · obtain ⟨k, parts⟩ := Nat.not_even_iff_odd.mp parity
        rw [show d = 2*k+1 by omega] at gap
        exact oddGap n k beyond hc gap
    · exact And.left
  change terms.ncard = 120
  rw [eq]
  exact CompositeRecordSearch.prefix_count

end OMA.R_oeis_a317518_R1_H1_R1
