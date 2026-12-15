CXX ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -pthread -Wall -Wextra

all: bin/qd_exact bin/qd_isd bin/qd_lin bin/qd

bin/qd_exact: src/qd_exact.cpp src/qd_common.hpp
	@mkdir -p bin
	$(CXX) $(CXXFLAGS) -o $@ $<

bin/qd_isd: src/qd_isd.cpp src/qd_common.hpp
	@mkdir -p bin
	$(CXX) $(CXXFLAGS) -o $@ $<

bin/qd: qd.sh
	@mkdir -p bin
	cp qd.sh bin/qd && chmod +x bin/qd

clean:
	rm -rf bin
.PHONY: all clean

bin/qd_lin: src/qd_lin.cpp src/qd_common.hpp
	@mkdir -p bin
	$(CXX) $(CXXFLAGS) -o $@ $<
