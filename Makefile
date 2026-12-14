# NovaSync - copia archivos entre 2 PS3 por internet (PSL1GHT)
# Requiere: PS3DEV y PSL1GHT en el entorno (lo prepara el workflow de GitHub Actions).

TARGET   = NovaSync
TITLE    = NovaSync
APPID    = NOVA00001
CONTENTID = UP0001-$(APPID)_00-0000000000000000

OFILES   = source/main.o

CFLAGS   = -O2 -Wall -Wno-format-truncation -std=gnu99 -mcpu=cell $(MACHDEP) -DNOVA_PS3 \
           -I$(PS3DEV)/ppu/include -I$(PSL1GHT)/ppu/include

LDFLAGS  = $(MACHDEP)

LIBS     = -lrsx -lgcm_sys -lio -lsysutil -lnetctl -lnet -lsysfs -lsysmodule -lrt -llv2 -lm

BUILDDIR = build

# Icono del XMB: ICON0.PNG (320x176) en la raiz del repo (sin el, PSL1GHT pone su icono generico)
ifneq ($(wildcard $(CURDIR)/ICON0.PNG),)
ICON0    = $(CURDIR)/ICON0.PNG
endif

include $(PSL1GHT)/ppu_rules

# make trae LD=ld por defecto y base_rules solo lo cambia si no existe: forzar ppu-gcc
LD = $(CC)

pkg: $(TARGET).pkg

clean:
	rm -rf $(TARGET)*.pkg $(TARGET).self $(TARGET).elf $(OFILES) $(BUILDDIR)
