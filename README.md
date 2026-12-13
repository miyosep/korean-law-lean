# 조희대 대법원장 탄핵소추안의 Lean 형식 검증

헌법재판소의 기존 탄핵심판 결정례를 바탕으로 Lean에서 판단 규칙을 형식화했다. 그 규칙을 고정한 뒤 조희대 대법원장 탄핵소추안에 적용했다.

**현재 확인된 가중 요소만으로는 기각이 나왔다.** 다만 미확정 사실에 따라 인용 가능성은 남아 있다.

[결과 해설](BenchResult.md) · [판단 규칙](Bench.lean) · [사건 적용](ApplyBench.lean) · [증거 대조표](EvidenceTable.md)

## 결과를 읽는 법

헌재 결정 7건을 비교해 만든 모형이다. 사람이 판례와 증거를 분류했고, Lean은 주어진 입력에서 어떤 결론이 나오는지 검증했다. 실제 헌재의 결정을 예측하거나 기각이 필연이라고 증명한 것은 아니다.

| 검증 범위 | Lean 출력 | 의미 |
|---|---|---|
| 현재 자료로 확인된 가중 요소만 반영 | `Bench.Result.reject` | 기각 |
| 미확정 요소의 가능한 값까지 반영 | `Bench.Result.undecided` | 기각과 인용 모두 가능 |

[소추안](sources/2223781.pdf) 205쪽에 따라 기관장 불출석을 독립된 위반에서 제외하고 [선서 거부만 다시 검사](Awareness.md)해도 두 결과는 같다.

## 직접 검증하기

Git, Python 3.10 이상, [elan](https://github.com/leanprover/elan)을 준비한 뒤 실행한다. Lean 버전은 [lean-toolchain](lean-toolchain)에 4.8.0으로 고정했다. Python 외부 패키지는 필요 없다.

```sh
git clone https://github.com/miyosep/korean-law-lean.git
cd korean-law-lean
python verify.py
```

Lean 실행 파일의 위치를 직접 지정하려면 `python verify.py --lean /path/to/lean`을 사용한다. 검증 스크립트는 [고정한 규칙과 입력의 해시](Bench.sha256)를 확인하고 Lean 파일 11개의 정리 137개를 검사한다.

## 자료

- [규칙 고정 절차와 한계](BenchProtocol.md) · [헌재 결정례 분석](Evidence.md)
- [탄핵소추안 원문](sources/2223781.pdf) · [조희대 대법원장 공개 반론](https://m.newsis.com/view/NISX20261210_0003904411)
- [선서 거부 추가 검증 코드](Awareness.lean) · [이전 실험과 검증 이력](Experiments.md)
