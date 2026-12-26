PYTHON ?= python3
export SOURCE_DATE_EPOCH = 1798070400
export OPENBLAS_NUM_THREADS = 1
export OMP_NUM_THREADS = 1
export MKL_NUM_THREADS = 1
export PYTHONHASHSEED = 0
export PYTHONOPTIMIZE =
export PYTHONDONTWRITEBYTECODE = 1
export TZ = UTC

.PHONY: all paper check reproduce decisions verify critical package portable

all: paper check

paper:
	mkdir -p build
	latexmk -pdf -outdir=build -interaction=nonstopmode -halt-on-error paper.tex

check:
	$(PYTHON) -m unittest discover -s checks -v

reproduce:
	$(PYTHON) checks/reproduce.py

decisions:
	mkdir -p build
	$(PYTHON) checks/decision.py examples/rational-pair.json build/decision-digests.json --systems build/threshold-examples
	cmp examples/decision-digests.json build/decision-digests.json
	$(PYTHON) checks/timing.py build/timing-digests.json --pair examples/rational-pair.json --systems build/threshold-examples
	cmp examples/timing-digests.json build/timing-digests.json

critical:
	$(PYTHON) -m unittest discover -s checks -p 'test_limiting_regimes.py' -v

verify:
	$(PYTHON) checks/package.py --verify
	$(PYTHON) checks/verify_delivery.py
	$(PYTHON) -S checks/exact_data.py

package: verify
	$(PYTHON) checks/package.py

portable: package
	$(PYTHON) checks/roundtrip.py
